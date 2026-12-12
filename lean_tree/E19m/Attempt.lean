import E19m.DirectChild

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19Attempt

/-- Soundness of one permutation witness: successful rechecking means the target catalog state
is exactly the relabeled insertion of the candidate block into the current state. -/
theorem attemptOK_sound {core candL perms : List ℕ} {mem : List ℕ → Bool}
    {bs : List ℕ} {b pid : ℕ} {t' : List ℕ}
    (hatt : attemptOK core candL perms mem bs b (pid, t') = true)
    (hp : permOK 13 (perms.getD pid 0) = true) :
    mem t' = true ∧
      stateOf core candL t' =
        img (posEquiv (by norm_num : 0 < 13) hp)
          (insert (decode 13 b) (bs.toFinset.image (decode 13))) := by
  classical
  simp only [attemptOK, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨⟨_hpid, hm'⟩, hse⟩ := hatt
  set g := posEquiv (by norm_num : 0 < 13) hp
  refine ⟨hm', ?_⟩
  have h1 : stateOf core candL t' =
      (((b :: bs).toFinset.image (decode 13))).image (Finset.map g.toEmbedding) := by
    unfold stateOf
    rw [← setEqB_toFinset hse, image_relabel (by norm_num : 0 < 13) hp]
  rw [h1, List.toFinset_cons, image_insert]

end E19Attempt
