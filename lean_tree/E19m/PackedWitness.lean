import E19m.SatTarget

/-!
Proof-oriented witness checker for packed saturation streams.

Unlike the optimized prototype, this keeps the exact `applyMaskPos` witness
transformation used by `E19SatTarget`, but replaces the very large numeric
`setBits` comparison by list containment.  The returned statement is already
the geometric insertion equality needed by the saturation step.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19SatTarget E19E2E

namespace E19PackedWitness

def setEqSmall (xs ys : List ℕ) : Bool :=
  xs.all (ys.contains ·) && ys.all (xs.contains ·)

theorem mem_of_contains_eq_true {x : ℕ} {xs : List ℕ} (h : xs.contains x = true) : x ∈ xs := by
  exact List.contains_iff.mp h

theorem setEqSmall_toFinset {xs ys : List ℕ} (h : setEqSmall xs ys = true) :
    xs.toFinset = ys.toFinset := by
  simp only [setEqSmall, Bool.and_eq_true, List.all_eq_true] at h
  ext x
  simp only [List.mem_toFinset]
  constructor
  · intro hx
    exact mem_of_contains_eq_true (h.1 x hx)
  · intro hx
    exact mem_of_contains_eq_true (h.2 x hx)


/-- Rows consumed in candidate-index order.  Predicates are abstract so the same
soundness lemma can be instantiated either by original `quickLegal/quickViable`
or by reflected bit-mask computations. -/
def scanIdxs (legal viable : ℕ → Bool) (attempt : ℕ → ℕ × List ℕ → Bool) :
    List ℕ → List (ℕ × List ℕ) → Bool
  | [], _ => true
  | a :: as, ws =>
    if legal a then
      if viable a then
        match ws with
        | w :: ws' => attempt a w && scanIdxs legal viable attempt as ws'
        | [] => false
      else scanIdxs legal viable attempt as ws
    else scanIdxs legal viable attempt as ws

theorem scanIdxs_sound {legal viable : ℕ → Bool} {attempt : ℕ → ℕ × List ℕ → Bool} :
    ∀ (as : List ℕ) (ws : List (ℕ × List ℕ)),
      scanIdxs legal viable attempt as ws = true →
      ∀ a ∈ as, legal a = true → viable a = true →
        ∃ w, attempt a w = true := by
  intro as
  induction as with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hl hv
    unfold scanIdxs at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hl, if_pos hv] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons w ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨w, h.1⟩
    · by_cases hc1 : legal c = true
      · rw [if_pos hc1] at h
        by_cases hc2 : viable c = true
        · rw [if_pos hc2] at h
          cases ws with
          | nil => exact absurd h (by simp)
          | cons w ws' =>
            simp only [Bool.and_eq_true] at h
            exact ih ws' h.2 b hb' hl hv
        · rw [if_neg hc2] at h
          exact ih ws h b hb' hl hv
      · rw [if_neg hc1] at h
        exact ih ws h b hb' hl hv

/-- Direct positional-permutation witness check.  `t'` is the target extension tuple;
catalog membership is established separately from the target index. -/
def attemptFast (core candL perms bs : List ℕ) (b pid : ℕ) (t' : List ℕ) : Bool :=
  decide (pid < perms.length) &&
    setEqSmall ((b :: bs).map (applyMaskPos 13 (perms.getD pid 0)))
      (blocksOf core candL t')

theorem attemptFast_sound {core candL perms bs : List ℕ} {b pid : ℕ} {t' : List ℕ}
    (hperm : perms.all (permOK 13) = true)
    (h : attemptFast core candL perms bs b pid t' = true)
    {W : Fam} {B : Finset (Fin 13)} {e : Fin 13 ≃ Fin 13}
    (hb : b = encode (B.map e.toEmbedding))
    (hW : (bs.toFinset.image (decode 13)) = img e W) :
    ∃ e' : Fin 13 ≃ Fin 13, stateOf core candL t' = img e' (insert B W) := by
  classical
  simp only [attemptFast, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpid, hse⟩ := h
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by norm_num : 0 < 13) hp with hg
  refine ⟨e.trans g, ?_⟩
  have h1 : stateOf core candL t' =
      ((b :: bs).toFinset.image (decode 13)).image (Finset.map g.toEmbedding) := by
    unfold stateOf
    rw [← setEqSmall_toFinset hse, image_relabel]
  rw [h1, List.toFinset_cons, image_insert, hb, decode_encode]
  rw [hW]
  ext X
  simp only [img, mem_image, mem_insert]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rcases hY with rfl | ⟨Z, hZ, rfl⟩
    · exact ⟨B, Or.inl rfl, by rw [Finset.map_map]; rfl⟩
    · exact ⟨Z, Or.inr hZ, by rw [Finset.map_map]; rfl⟩
  · rintro ⟨Z, hZ, rfl⟩
    rcases hZ with rfl | hZ
    · exact ⟨Z.map e.toEmbedding, Or.inl rfl, by rw [Finset.map_map]; rfl⟩
    · exact ⟨Z.map e.toEmbedding, Or.inr ⟨Z, hZ, rfl⟩, by rw [Finset.map_map]; rfl⟩

end E19PackedWitness

#print axioms E19PackedWitness.attemptFast_sound
#print axioms E19PackedWitness.scanIdxs_sound
