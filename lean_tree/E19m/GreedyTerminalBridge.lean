import E19m.GreedyTerminalCompute
import E19m.SplitUnionBridge

/-!
Soundness of deterministic greedy terminal replay.  Only the final packed assignment
mathematically matters; the greedy search itself is untrusted because the assignment is
rechecked in the original vertex labeling.
-/

namespace E19GreedyTerminal

open E19Split E19Atomic E19AtomicMask

theorem valid_of_greedyPackedOriginal {p : List Nat} {lines : List Nat} {packed : Nat}
    (h : greedyPackedOriginal p lines = some packed) :
    colorCertificateOK 13 (completeBlocks 13 lines) packed = true := by
  unfold greedyPackedOriginal at h
  cases hb : bigAssign (lines.map (applyPerm p)) with
  | none => simp [hb] at h
  | some bigcolored =>
    cases hp : pairAssign bigcolored with
    | none => simp [hb, hp] at h
    | some paircolors =>
      simp [hb, hp] at h
      rcases h with ⟨_, hvalid, hpck⟩
      rw [← hpck]
      exact unionColorCertificate_imp_colorCertificate hvalid

theorem some_perm_of_firstSomePerm {pis : List Nat} {lines : List Nat} {packed : Nat}
    (h : firstSomePerm pis lines = some packed) :
    ∃ pi ∈ pis, greedyPackedPerm pi lines = some packed := by
  induction pis with
  | nil => simp [firstSomePerm] at h
  | cons pi rest ih =>
    simp only [firstSomePerm] at h
    cases hpi : greedyPackedPerm pi lines with
    | none =>
      rw [hpi] at h
      obtain ⟨q, hq, hgq⟩ := ih h
      exact ⟨q, by simp [hq], hgq⟩
    | some r =>
      rw [hpi] at h
      injection h with hr
      subst r
      exact ⟨pi, by simp, hpi⟩

theorem valid_of_greedyPacked3 {lines : List Nat} {packed : Nat}
    (h : greedyPacked3 lines = some packed) :
    colorCertificateOK 13 (completeBlocks 13 lines) packed = true := by
  obtain ⟨pi, _, hp⟩ := some_perm_of_firstSomePerm h
  exact valid_of_greedyPackedOriginal hp

theorem proper_coloring_completeBlocks_of_directGreedyOK3 {large : List Nat}
    (h : directGreedyOK3 large = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  unfold directGreedyOK3 at h
  cases hp : greedyPacked3 large with
  | none => simp [hp] at h
  | some packed =>
    exact E19Split.colorCertificate_sound (valid_of_greedyPacked3 hp)

theorem valid_of_greedyPacked20 {lines : List Nat} {packed : Nat}
    (h : greedyPacked20 lines = some packed) :
    colorCertificateOK 13 (completeBlocks 13 lines) packed = true := by
  obtain ⟨pi, _, hp⟩ := some_perm_of_firstSomePerm h
  exact valid_of_greedyPackedOriginal hp

theorem proper_coloring_completeBlocks_of_directGreedyOK20 {large : List Nat}
    (h : directGreedyOK20 large = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  unfold directGreedyOK20 at h
  cases hp : greedyPacked20 large with
  | none => simp [hp] at h
  | some packed =>
    exact E19Split.colorCertificate_sound (valid_of_greedyPacked20 hp)

#print axioms proper_coloring_completeBlocks_of_directGreedyOK3
#print axioms proper_coloring_completeBlocks_of_directGreedyOK20

end E19GreedyTerminal
