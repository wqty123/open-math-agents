import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Order-8 critical-graph census: component arithmetic core

This file formalizes the finite excess/independence step of the structural census.
A raw component is described by its size and whether it is a cycle. For a valid
connected max-degree-two component, `rawCliqueCover` is the minimum number of
cliques needed to cover the component in the complement graph, and `rawAlpha` is
its independence number. Components with excess at most two are normalized to the
eight small types `K1`, `P2..P5`, and `C3..C5`.

The main theorem shows that total size 8, clique-cover number 6, independence
number at most 5, and total excess 2 force the normalized component multiset to be
exactly `C5 + 3K1`. The remaining graph-theoretic bridge obligations are:
(1) minimum degree at least 5 in the primal implies maximum degree at most 2 in
the complement; (2) connected max-degree-two components are paths/cycles/isolates;
(3) primal colorings correspond to clique covers of the complement; and
(4) the complement of `C5 + 3K1` is `K3 join C5`.
-/

theorem mem_le_map_sum {α} (f : α → Nat) {a} {l : List α} (h : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => cases h
  | cons x s ih =>
      simp at h
      cases h with
      | inl hx =>
          subst hx
          simp
      | inr hm =>
          have := ih hm
          simp
          omega


theorem ceil_half_le_self (s : Nat) (hs : 1 ≤ s) : (s+1)/2 ≤ s := by
  omega

theorem map_sum_le_map_sum {α} (f g : α → Nat) (l : List α)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x s ih =>
      have hx : f x ≤ g x := h x (by simp)
      have hs : ∀ y ∈ s, f y ≤ g y := by intro y hy; exact h y (by simp [hy])
      have ihs := ih hs
      simp
      omega

theorem map_sub_sum_eq_sub_sum {α} (f g : α → Nat) (l : List α)
    (h : ∀ x ∈ l, g x ≤ f x) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x s ih =>
      have hx : g x ≤ f x := h x (by simp)
      have hs : ∀ y ∈ s, g y ≤ f y := by intro y hy; exact h y (by simp [hy])
      have ihs := ih hs
      have hsumle : (s.map g).sum ≤ (s.map f).sum := by
        exact map_sum_le_map_sum g f s hs
      simp at ihs ⊢
      omega

/-- Raw connected max-degree-two component data: number of vertices and whether it is a cycle. -/
structure RawComp where
  size : Nat
  cycle : Bool

def validRawComp (c : RawComp) : Prop :=
  1 ≤ c.size ∧ (c.cycle = true → 3 ≤ c.size)

def rawCliqueCover (c : RawComp) : Nat :=
  if c.cycle = true ∧ c.size = 3 then 1 else (c.size + 1) / 2

def rawAlpha (c : RawComp) : Nat :=
  if c.cycle then c.size / 2 else (c.size + 1) / 2

def rawExcess (c : RawComp) : Nat := c.size - rawCliqueCover c


theorem rawCliqueCover_le_size (c : RawComp) (hv : validRawComp c) :
    rawCliqueCover c ≤ c.size := by
  unfold rawCliqueCover
  by_cases h : c.cycle = true ∧ c.size = 3
  · simp [h]
  · simp [h]
    exact ceil_half_le_self c.size hv.1


/-- A valid component on at most eight vertices whose excess is at most two has size at most five. -/
theorem rawComp_size_le_five_of_excess_le_two (c : RawComp)
    (hv : validRawComp c) (hs : c.size ≤ 8) (he : rawExcess c ≤ 2) : c.size ≤ 5 := by
  obtain ⟨sz,b⟩ := c
  have hs0 : 1 ≤ sz := hv.1
  interval_cases sz <;> cases hb : b <;> simp [rawExcess, rawCliqueCover, hb] at he ⊢

inductive CompType where
  | iso | P2 | P3 | P4 | P5 | C3 | C4 | C5
deriving DecidableEq

/-- Normalize a small valid raw component. Values outside the small range are unused. -/
def normalizeRawComp (c : RawComp) : CompType :=
  if c.cycle then
    if c.size = 3 then .C3 else if c.size = 4 then .C4 else if c.size = 5 then .C5 else .iso
  else
    if c.size = 1 then .iso else if c.size = 2 then .P2 else if c.size = 3 then .P3 else
    if c.size = 4 then .P4 else if c.size = 5 then .P5 else .iso

namespace CompType

def size : CompType → Nat
  | .iso => 1 | .P2 => 2 | .P3 => 3 | .P4 => 4 | .P5 => 5 | .C3 => 3 | .C4 => 4 | .C5 => 5

def cliqueCover : CompType → Nat
  | .iso => 1 | .P2 => 1 | .P3 => 2 | .P4 => 2 | .P5 => 3 | .C3 => 1 | .C4 => 2 | .C5 => 3

def alpha : CompType → Nat
  | .iso => 1 | .P2 => 1 | .P3 => 2 | .P4 => 2 | .P5 => 3 | .C3 => 1 | .C4 => 2 | .C5 => 2

end CompType

theorem normalizeRawComp_spec (c : RawComp)
    (hv : validRawComp c) (hs : c.size ≤ 5) :
    CompType.size (normalizeRawComp c) = c.size ∧
    CompType.cliqueCover (normalizeRawComp c) = rawCliqueCover c ∧
    CompType.alpha (normalizeRawComp c) = rawAlpha c := by
  obtain ⟨sz,b⟩ := c
  have hs0 : 1 ≤ sz := hv.1
  interval_cases sz <;> cases hb : b <;>
    simp [normalizeRawComp, CompType.size, CompType.cliqueCover, CompType.alpha,
      rawCliqueCover, rawAlpha, validRawComp, hb] at hv ⊢

namespace CompType

def countType (t : CompType) (cs : List CompType) : Nat := List.count t cs

theorem sizeSum_eq_weighted (cs : List CompType) :
    (cs.map size).sum =
      (countType .iso cs) + 2*(countType .P2 cs) + 3*(countType .P3 cs) +
      4*(countType .P4 cs) + 5*(countType .P5 cs) + 3*(countType .C3 cs) +
      4*(countType .C4 cs) + 5*(countType .C5 cs) := by
  induction cs with
  | nil => simp [countType]
  | cons a s ih =>
      cases a <;> simp [countType, size] at ih ⊢ <;> omega

theorem cliqueCoverSum_eq_weighted (cs : List CompType) :
    (cs.map cliqueCover).sum =
      (countType .iso cs) + (countType .P2 cs) + 2*(countType .P3 cs) +
      2*(countType .P4 cs) + 3*(countType .P5 cs) + (countType .C3 cs) +
      2*(countType .C4 cs) + 3*(countType .C5 cs) := by
  induction cs with
  | nil => simp [countType]
  | cons a s ih =>
      cases a <;> simp [countType, cliqueCover] at ih ⊢ <;> omega

theorem alphaSum_eq_weighted (cs : List CompType) :
    (cs.map alpha).sum =
      (countType .iso cs) + (countType .P2 cs) + 2*(countType .P3 cs) +
      2*(countType .P4 cs) + 3*(countType .P5 cs) + (countType .C3 cs) +
      2*(countType .C4 cs) + 2*(countType .C5 cs) := by
  induction cs with
  | nil => simp [countType]
  | cons a s ih =>
      cases a <;> simp [countType, alpha] at ih ⊢ <;> omega

theorem small_component_counts_unique (cs : List CompType)
    (hsize : (cs.map size).sum = 8)
    (hcc : (cs.map cliqueCover).sum = 6)
    (halpha : (cs.map alpha).sum ≤ 5) :
    countType .iso cs = 3 ∧ countType .P2 cs = 0 ∧ countType .P3 cs = 0 ∧
    countType .P4 cs = 0 ∧ countType .P5 cs = 0 ∧ countType .C3 cs = 0 ∧
    countType .C4 cs = 0 ∧ countType .C5 cs = 1 := by
  have hs := sizeSum_eq_weighted cs
  have hc := cliqueCoverSum_eq_weighted cs
  have ha := alphaSum_eq_weighted cs
  omega

/-- The unique surviving component profile of the order-eight census. -/
def canonicalComponents : List CompType := [.iso,.iso,.iso,.C5]

theorem small_component_list_perm (cs : List CompType)
    (hsize : (cs.map size).sum = 8)
    (hcc : (cs.map cliqueCover).sum = 6)
    (halpha : (cs.map alpha).sum ≤ 5) :
    List.Perm cs canonicalComponents := by
  have h := small_component_counts_unique cs hsize hcc halpha
  rw [List.perm_iff_count]
  intro a
  cases a <;> simp [countType, canonicalComponents] at h ⊢
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2

theorem canonicalComponents_profile :
    (canonicalComponents.map size).sum = 8 ∧
    (canonicalComponents.map cliqueCover).sum = 6 ∧
    (canonicalComponents.map alpha).sum = 5 := by
  decide

end CompType

/-- Raw-component census theorem. The excess input is the finite arithmetic form of
`8 - 6 = 2`; it both excludes components of size at least six and selects the small
component table. -/
theorem raw_component_census_unique (cs : List RawComp)
    (hvalid : ∀ c ∈ cs, validRawComp c)
    (hsize : (cs.map RawComp.size).sum = 8)
    (hcc : (cs.map rawCliqueCover).sum = 6)
    (halpha : (cs.map rawAlpha).sum ≤ 5) :
    List.Perm (cs.map normalizeRawComp) CompType.canonicalComponents := by

  have hexcess : (cs.map rawExcess).sum = 2 := by
    have hpoint : ∀ c ∈ cs, rawCliqueCover c ≤ c.size := by
      intro c hc
      exact rawCliqueCover_le_size c (hvalid c hc)
    have hsub := map_sub_sum_eq_sub_sum RawComp.size rawCliqueCover cs hpoint
    change (cs.map rawExcess).sum = (cs.map RawComp.size).sum - (cs.map rawCliqueCover).sum at hsub
    omega
  have hsmall : ∀ c ∈ cs, c.size ≤ 5 := by
    intro c hc
    have hs8 : c.size ≤ 8 := by
      have hle := mem_le_map_sum RawComp.size hc
      omega
    have he2 : rawExcess c ≤ 2 := by
      have hle := mem_le_map_sum rawExcess hc
      omega
    exact rawComp_size_le_five_of_excess_le_two c (hvalid c hc) hs8 he2
  have hspec : ∀ c ∈ cs,
      CompType.size (normalizeRawComp c) = c.size ∧
      CompType.cliqueCover (normalizeRawComp c) = rawCliqueCover c ∧
      CompType.alpha (normalizeRawComp c) = rawAlpha c := by
    intro c hc
    exact normalizeRawComp_spec c (hvalid c hc) (hsmall c hc)
  have hmapsize :
      cs.map (fun c => CompType.size (normalizeRawComp c)) = cs.map RawComp.size := by
    exact List.map_congr_left (fun c hc => (hspec c hc).1)
  have hmapcc :
      cs.map (fun c => CompType.cliqueCover (normalizeRawComp c)) = cs.map rawCliqueCover := by
    exact List.map_congr_left (fun c hc => (hspec c hc).2.1)
  have hmapalpha :
      cs.map (fun c => CompType.alpha (normalizeRawComp c)) = cs.map rawAlpha := by
    exact List.map_congr_left (fun c hc => (hspec c hc).2.2)
  apply CompType.small_component_list_perm
  · rw [List.map_map]
    change (cs.map (fun c => CompType.size (normalizeRawComp c))).sum = 8
    rw [hmapsize]
    exact hsize
  · rw [List.map_map]
    change (cs.map (fun c => CompType.cliqueCover (normalizeRawComp c))).sum = 6
    rw [hmapcc]
    exact hcc
  · rw [List.map_map]
    change (cs.map (fun c => CompType.alpha (normalizeRawComp c))).sum ≤ 5
    rw [hmapalpha]
    exact halpha

#print axioms raw_component_census_unique
#print axioms rawCliqueCover_le_size
#print axioms normalizeRawComp_spec
#print axioms rawComp_size_le_five_of_excess_le_two
#print axioms CompType.small_component_list_perm
#print axioms CompType.canonicalComponents_profile
