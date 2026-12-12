import Mathlib

/-!
Bridge from natural-list permutations of `[0,1,2,3,4,5]` to genuine equivalences of `Fin 6`.
This is the semantic interface needed by finite padding/census certificates that store a
permutation as six natural entries.
-/

namespace E19NatPermFin6

def canonical6 : List ℕ := [0,1,2,3,4,5]

theorem lt6_of_mem_canonical6 {x : ℕ} (hx : x ∈ canonical6) : x < 6 := by
  simp [canonical6] at hx
  omega

def finOfLt6 (x : ℕ) (hx : x < 6) : Fin 6 := ⟨x, hx⟩

def memCanonical6Lt6 : ∀ x ∈ canonical6, x < 6 := by
  intro x hx
  exact lt6_of_mem_canonical6 hx

def memLt6_of_perm (perm : List ℕ) (h : List.Perm perm canonical6) :
    ∀ x ∈ perm, x < 6 := by
  intro x hx
  exact lt6_of_mem_canonical6 ((h.mem_iff).mp hx)

/-- Convert a list permutation of `canonical6` into the corresponding list of `Fin 6` entries. -/
abbrev finPermList (perm : List ℕ) (h : List.Perm perm canonical6) : List (Fin 6) :=
  perm.pmap finOfLt6 (memLt6_of_perm perm h)

theorem finPermList_canonical6 :
    finPermList canonical6 (List.Perm.refl canonical6) = List.finRange 6 := by
  decide

theorem finPermList_perm_finRange (perm : List ℕ) (h : List.Perm perm canonical6) :
    List.Perm (finPermList perm h) (List.finRange 6) := by
  have hp : List.Perm
      (perm.pmap finOfLt6 (memLt6_of_perm perm h))
      (canonical6.pmap finOfLt6 memCanonical6Lt6) :=
    List.Perm.pmap finOfLt6 h
  have hc : canonical6.pmap finOfLt6 memCanonical6Lt6 = List.finRange 6 := by
    decide
  simpa [finPermList, hc] using hp

theorem finPermList_nodup (perm : List ℕ) (h : List.Perm perm canonical6) :
    (finPermList perm h).Nodup := by
  exact (List.Perm.nodup_iff (finPermList_perm_finRange perm h)).mpr (List.nodup_finRange 6)

theorem finPermList_forall_mem (perm : List ℕ) (h : List.Perm perm canonical6) :
    ∀ x : Fin 6, x ∈ finPermList perm h := by
  intro x
  rw [List.Perm.mem_iff (finPermList_perm_finRange perm h)]
  exact List.mem_finRange x

theorem finPermList_length (perm : List ℕ) (h : List.Perm perm canonical6) :
    (finPermList perm h).length = 6 := by
  have hl := List.Perm.length_eq (finPermList_perm_finRange perm h)
  simpa using hl

/-- The genuine `Fin 6` equivalence encoded by a natural-list permutation.  Entry `i` of the
input list is the image of `i`; see the application lemma below. -/
def equivOfNatPerm (perm : List ℕ) (h : List.Perm perm canonical6) : Fin 6 ≃ Fin 6 :=
  (finCongr (finPermList_length perm h)).symm.trans
    (List.Nodup.getEquivOfForallMemList _ (finPermList_nodup perm h)
      (finPermList_forall_mem perm h))

/-- Raw equivalence indexed by the converted list itself.  Its length is6 by
`finPermList_length`; keeping this type avoids dependent casts in the alignment lemma. -/
def equivOfNatPermRaw (perm : List ℕ) (h : List.Perm perm canonical6) :
    Fin (finPermList perm h).length ≃ Fin 6 :=
  List.Nodup.getEquivOfForallMemList _ (finPermList_nodup perm h)
    (finPermList_forall_mem perm h)

/-- Semantic alignment: the `i`th entry of the natural permutation is the image of the
corresponding raw index. -/
theorem equivOfNatPermRaw_apply_val (perm : List ℕ) (h : List.Perm perm canonical6)
    (i : Fin (finPermList perm h).length) :
    ((equivOfNatPermRaw perm h i) : ℕ) = perm.getD i.1 0 := by
  have hi : i.1 < perm.length := by
    have hi0 := i.2
    simpa [finPermList] using hi0
  unfold equivOfNatPermRaw
  rw [List.Nodup.getEquivOfForallMemList_apply]
  unfold finPermList
  rw [List.get_eq_getElem]
  rw [List.getElem_pmap]
  rw [List.getD_eq_getElem perm 0 hi]
  rfl

end E19NatPermFin6
