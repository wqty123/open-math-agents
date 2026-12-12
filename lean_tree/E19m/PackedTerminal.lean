import E19m.TerminalColoringBridge
import E19m.SatTarget

/-!
Soundness bridge for dense packed terminal rows.

The generated kernel artifacts use a dense node-indexed table. Entries are zero for
nonterminal nodes; nonzero type0 entries pack the positional vertex permutation `w` and the
large-block coloring `packed` into one small natural. This file proves the reflective half:
if the scan accepts, every exact-support catalog node has a semantic terminal coloring.
-/

namespace E19PackedTerminal

open Finset
open E19Sat E19SatTarget E19AtomicMask E19TerminalColoringBridge E19E2E E19TerminalScan

theorem scanTerminalNodes_sound {target : ℕ} {core : List ℕ}
    {extOfNode : ℕ → List ℕ} {candAt termEntryAt : ℕ → ℕ} :
    ∀ (fuel limit i : ℕ),
      scanTerminalNodes target core extOfNode candAt termEntryAt fuel limit i = true →
      ∀ j, i ≤ j → j < limit →
        popc (supBits (core ++ (extOfNode j).map candAt)) = target →
        terminalEntryValid (termEntryAt j) = true ∧
        termRowOK 13 (terminalEntryW (termEntryAt j))
          (core ++ (extOfNode j).map candAt) (terminalEntryPacked (termEntryAt j)) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro limit i h
    simp [scanTerminalNodes] at h
  | succ fuel ih =>
    intro limit i h j hij hjlt hexact
    unfold scanTerminalNodes at h
    by_cases hi : limit ≤ i
    · omega
    · rw [if_neg hi] at h
      by_cases hcur : popc (supBits (core ++ (extOfNode i).map candAt)) = target
      · rw [if_pos (by simpa using hcur)] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨hvr, hrest⟩ := h
        obtain ⟨hvalid, hrow⟩ := hvr
        rcases eq_or_lt_of_le hij with rfl | hgt
        · exact ⟨hvalid, hrow⟩
        · exact ih limit (i+1) hrest j (by omega) hjlt hexact
      · rw [if_neg (by simpa using hcur)] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨hz, hrest⟩ := h
        have hne : i ≠ j := by
          intro hijeq
          subst j
          exact hcur hexact
        exact ih limit (i+1) hrest j (by omega) hjlt hexact

/-- `Colored` and the terminal-certificate predicate are the same large/pair-edge coloring
statement; only the names of the eligibility predicate differ. -/
theorem terminalCertificateColoring_of_colored {F : Finset (Finset (Fin 13))}
    (h : Colored F) : TerminalCertificateColoring F := by
  rcases h with ⟨c,hc⟩
  refine ⟨c,?_⟩
  intro A B hA hB hne hmeet
  apply hc
  · rcases hA with hA | ⟨hcard,hlin⟩
    · exact Or.inl hA
    · exact Or.inr ⟨hcard,hlin⟩
  · rcases hB with hB | ⟨hcard,hlin⟩
    · exact Or.inl hB
    · exact Or.inr ⟨hcard,hlin⟩
  · exact hne
  · exact hmeet


theorem map_candAt_eq_getD {candL : List ℕ} {candAt : ℕ → ℕ}
    (hcand : ∀ a, candAt a = candL.getD a 0) : ∀ t : List ℕ,
    t.map candAt = t.map (fun a => candL.getD a 0)
  | [] => rfl
  | a :: t => by simp [hcand a, map_candAt_eq_getD hcand t]


theorem map_candAt_eq_getD_of_mem {candL : List ℕ} {candAt : ℕ → ℕ} :
    ∀ {t : List ℕ}, (∀ a, a ∈ t → candAt a = candL.getD a 0) →
      t.map candAt = t.map (fun a => candL.getD a 0)
  | [], _ => rfl
  | a :: t, hcand => by
      simp [hcand a (by simp),
        map_candAt_eq_getD_of_mem (t := t) (fun b hb => hcand b (by simp [hb]))]

/-- Reflection of one dense terminal row into the exact semantic family represented by its
catalog node.  The equality hypotheses are the catalog/reflection facts supplied by the
generated artifact. -/
theorem terminal_row_certificate {target : ℕ} {core candL : List ℕ}
    {extOfNode : ℕ → List ℕ} {candAt termEntryAt : ℕ → ℕ} {node : ℕ}
    (hsupport : popc (supBits (core ++ (extOfNode node).map candAt)) = target)
    (hvalid : terminalEntryValid (termEntryAt node) = true)
    (hrow : termRowOK 13 (terminalEntryW (termEntryAt node))
      (core ++ (extOfNode node).map candAt) (terminalEntryPacked (termEntryAt node)) = true)
    (hcand : ∀ a, a ∈ extOfNode node → candAt a = candL.getD a 0) :
    TerminalCertificateColoring (stateOf core candL (extOfNode node)) := by
  have hblocks : core ++ (extOfNode node).map candAt = blocksOf core candL (extOfNode node) := by
    unfold blocksOf
    rw [map_candAt_eq_getD_of_mem hcand]
  have hb : supExact target (blocksOf core candL (extOfNode node)) = true := by
    rw [← hblocks]
    simpa [supExact] using hsupport
  have hrowT : termRowT target core candL (extOfNode node)
      (.t0 (terminalEntryW (termEntryAt node)) (terminalEntryPacked (termEntryAt node))) = true := by
    simp [termRowT, ← hblocks, hrow]
  exact terminalCertificateColoring_of_colored (termRowT_sound hrowT hb)


theorem scanTerminalNodesT1_sound {target : ℕ} {core : List ℕ}
    {extOfNode : ℕ → List ℕ} {candAt termEntryAt : ℕ → ℕ}
    {term1At : ℕ → ℕ × List (ℕ × ℕ × ℕ)} :
    ∀ (fuel limit i : ℕ),
      scanTerminalNodesT1 target core extOfNode candAt termEntryAt term1At fuel limit i = true →
      ∀ j, i ≤ j → j < limit →
        popc (supBits (core ++ (extOfNode j).map candAt)) = target →
        terminalRowDenseOK term1At (termEntryAt j)
          (core ++ (extOfNode j).map candAt) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro limit i h
    simp [scanTerminalNodesT1] at h
  | succ fuel ih =>
    intro limit i h j hij hjlt hexact
    unfold scanTerminalNodesT1 at h
    by_cases hi : limit ≤ i
    · omega
    · rw [if_neg hi] at h
      by_cases hcur : popc (supBits (core ++ (extOfNode i).map candAt)) = target
      · rw [if_pos (by simpa using hcur)] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨hrow, hrest⟩ := h
        rcases eq_or_lt_of_le hij with rfl | hgt
        · exact hrow
        · exact ih limit (i+1) hrest j (by omega) hjlt hexact
      · rw [if_neg (by simpa using hcur)] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨hz, hrest⟩ := h
        have hne : i ≠ j := by
          intro hijeq
          subst j
          exact hcur hexact
        exact ih limit (i+1) hrest j (by omega) hjlt hexact

theorem terminal_row_certificate_t1 {target : ℕ} {core candL : List ℕ}
    {extOfNode : ℕ → List ℕ} {candAt termEntryAt : ℕ → ℕ}
    {term1At : ℕ → ℕ × List (ℕ × ℕ × ℕ)} {node : ℕ}
    (hsupport : popc (supBits (core ++ (extOfNode node).map candAt)) = target)
    (hrow : terminalRowDenseOK term1At (termEntryAt node)
      (core ++ (extOfNode node).map candAt) = true)
    (hcand : ∀ a, a ∈ extOfNode node → candAt a = candL.getD a 0) :
    TerminalCertificateColoring (stateOf core candL (extOfNode node)) := by
  have hblocks : core ++ (extOfNode node).map candAt = blocksOf core candL (extOfNode node) := by
    unfold blocksOf
    rw [map_candAt_eq_getD_of_mem hcand]
  have hb : supExact target (blocksOf core candL (extOfNode node)) = true := by
    rw [← hblocks]
    simpa [supExact] using hsupport
  unfold terminalRowDenseOK at hrow
  simp only [Bool.and_eq_true] at hrow
  obtain ⟨hvalid, hrow⟩ := hrow
  cases htype : terminalEntryType1 (termEntryAt node) with
  | false =>
    rw [htype] at hrow
    simp at hrow
    have hrowT : termRowT target core candL (extOfNode node)
        (.t0 (terminalEntryW (termEntryAt node)) (terminalEntryPacked (termEntryAt node))) = true := by
      simp [termRowT, ← hblocks, hrow]
    exact terminalCertificateColoring_of_colored (termRowT_sound hrowT hb)
  | true =>
    rw [htype] at hrow
    simp at hrow
    let r := term1At (terminalEntryT1Index (termEntryAt node))
    have hrowT : termRowT target core candL (extOfNode node) (.t1 r.1 r.2) = true := by
      simp [termRowT, ← hblocks]
      exact hrow
    exact terminalCertificateColoring_of_colored (termRowT_sound hrowT hb)


theorem scanTerminalListT1_sound {target : ℕ} {core : List ℕ}
    {extOfNode : ℕ → List ℕ} {candAt termEntryAt : ℕ → ℕ}
    {term1At : ℕ → ℕ × List (ℕ × ℕ × ℕ)} {inds : List ℕ}
    (hscan : scanTerminalListT1 target core extOfNode candAt termEntryAt term1At inds = true)
    {j : ℕ} (hj : j ∈ inds)
    (hexact : popc (supBits (core ++ (extOfNode j).map candAt)) = target) :
    terminalRowDenseOK term1At (termEntryAt j)
      (core ++ (extOfNode j).map candAt) = true := by
  have h := List.all_eq_true.mp hscan j hj
  unfold terminalNodeDenseOK at h
  rw [if_pos (by simpa using hexact)] at h
  exact h

theorem scanTerminalListT1_append {target : ℕ} {core : List ℕ}
    {extOfNode : ℕ → List ℕ} {candAt termEntryAt : ℕ → ℕ}
    {term1At : ℕ → ℕ × List (ℕ × ℕ × ℕ)} {xs ys : List ℕ}
    (hx : scanTerminalListT1 target core extOfNode candAt termEntryAt term1At xs = true)
    (hy : scanTerminalListT1 target core extOfNode candAt termEntryAt term1At ys = true) :
    scanTerminalListT1 target core extOfNode candAt termEntryAt term1At (xs ++ ys) = true := by
  unfold scanTerminalListT1 at hx hy ⊢
  rw [List.all_append, hx, hy]
  rfl

#print axioms E19PackedTerminal.scanTerminalNodes_sound
#print axioms E19PackedTerminal.terminal_row_certificate
#print axioms E19PackedTerminal.scanTerminalNodesT1_sound
#print axioms E19PackedTerminal.terminal_row_certificate_t1
#print axioms E19PackedTerminal.scanTerminalListT1_sound

end E19PackedTerminal
