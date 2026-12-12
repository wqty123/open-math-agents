import Order8ComplementScanReflection

/-! 
# Canonical encoding of a finite order-eight graph as a scan edge bitmask
-/
namespace Order8ComplementBitmask

def edgeMaskOfList (adj : Nat → Bool) : List Nat → Nat
  | [] => 0
  | p :: ps => (if adj p then 1 <<< p else 0) ||| edgeMaskOfList adj ps

theorem testBit_edgeMaskOfList (adj : Nat → Bool) (ps : List Nat) (i : Nat) :
    (edgeMaskOfList adj ps).testBit i =
      ps.any (fun p => adj p && decide (p = i)) := by
  induction ps with
  | nil => simp [edgeMaskOfList]
  | cons p xs ih =>
      by_cases ha : adj p
      · simp [edgeMaskOfList, ha, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      · simp [edgeMaskOfList, ha, ih]

def pairPosition (u v : Fin 8) : Nat :=
  let a := min u v
  let b := max u v
  7 * a.val - a.val * (a.val - 1) / 2 + (b.val - a.val - 1)

theorem pairPosition_lt28 (u v : Fin 8) (hne : u ≠ v) : pairPosition u v < 28 := by
  fin_cases u <;> fin_cases v <;> simp at hne ⊢ <;> decide

theorem endpointMatch_pairAt_pairPosition (u v : Fin 8) (hne : u ≠ v) :
    endpointMatch (pairAt (pairPosition u v)) u v = true := by
  fin_cases u <;> fin_cases v <;> simp at hne ⊢ <;> decide

def maskOfGraph (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] : Nat :=
  edgeMaskOfList (fun p => decide (G.Adj (pairAt p).1 (pairAt p).2)) (List.range 28)

theorem adj_of_endpointMatch {G : SimpleGraph (Fin 8)} {uv : Fin 8 × Fin 8} {u v : Fin 8}
    (hm : endpointMatch uv u v = true) (hadj : G.Adj uv.1 uv.2) : G.Adj u v := by
  unfold endpointMatch at hm
  simp at hm
  rcases hm with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · subst u; subst v; exact hadj
  · subst u; subst v; exact G.adj_symm hadj


theorem adj_pairAt_of_endpointMatch {G : SimpleGraph (Fin 8)} {uv : Fin 8 × Fin 8} {u v : Fin 8}
    (hm : endpointMatch uv u v = true) (hadj : G.Adj u v) : G.Adj uv.1 uv.2 := by
  unfold endpointMatch at hm
  simp at hm
  rcases hm with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · subst u; subst v; exact hadj
  · subst u; subst v; exact G.adj_symm hadj

theorem maskAdj_maskOfGraph_iff (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (u v : Fin 8) (hne : u ≠ v) :
    maskAdj (maskOfGraph G) u v = true ↔ G.Adj u v := by
  constructor
  · intro hm
    rw [maskAdj, List.any_eq_true] at hm
    obtain ⟨p,hprange,hcond⟩ := hm
    have hboth : (maskOfGraph G).testBit p = true ∧ endpointMatch (pairAt p) u v = true := by
      simpa using hcond
    obtain ⟨hbit,hem⟩ := hboth
    rw [maskOfGraph, testBit_edgeMaskOfList] at hbit
    obtain ⟨q,hqrange,hqcond⟩ := List.any_eq_true.mp hbit
    have hqboth : decide (G.Adj (pairAt q).1 (pairAt q).2) = true ∧ decide (q = p) = true := by
      simpa using hqcond
    have hqp : q = p := of_decide_eq_true hqboth.2
    subst q
    have hadjp : G.Adj (pairAt p).1 (pairAt p).2 := of_decide_eq_true hqboth.1
    exact adj_of_endpointMatch hem hadjp
  · intro hadj
    let p := pairPosition u v
    rw [maskAdj, List.any_eq_true]
    refine ⟨p,List.mem_range.mpr (pairPosition_lt28 u v hne), ?_⟩
    have hem : endpointMatch (pairAt p) u v = true :=
      endpointMatch_pairAt_pairPosition u v hne
    have hadjp : G.Adj (pairAt p).1 (pairAt p).2 :=
      adj_pairAt_of_endpointMatch hem hadj
    have hbit : (maskOfGraph G).testBit p = true := by
      rw [maskOfGraph, testBit_edgeMaskOfList]
      apply List.any_eq_true.mpr
      refine ⟨p,List.mem_range.mpr (pairPosition_lt28 u v hne), ?_⟩
      have hdec : decide (G.Adj (pairAt p).1 (pairAt p).2) = true := decide_eq_true hadjp
      simp [hdec]
    simp [hbit,hem]

theorem graphOfMask_maskOfGraph_adj_iff (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (u v : Fin 8) :
    (graphOfMask (maskOfGraph G)).Adj u v ↔ G.Adj u v := by
  by_cases hne : u = v
  · subst v
    constructor
    · intro h
      exact False.elim (h.1 rfl)
    · intro h
      exact False.elim (SimpleGraph.irrefl G h)
  · constructor
    · intro h
      exact (maskAdj_maskOfGraph_iff G u v hne).mp h.2
    · intro h
      exact ⟨hne,(maskAdj_maskOfGraph_iff G u v hne).mpr h⟩

#print axioms adj_of_endpointMatch
#print axioms adj_pairAt_of_endpointMatch
#print axioms maskAdj_maskOfGraph_iff
#print axioms graphOfMask_maskOfGraph_adj_iff
end Order8ComplementBitmask
