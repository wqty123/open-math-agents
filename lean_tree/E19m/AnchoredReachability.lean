import Mathlib

namespace AnchoredInduction

variable {n : ℕ} {ι : Type*}

def legalStepProp (states : ι → Finset (Finset (Fin n)))
    (Legal : Finset (Finset (Fin n)) → Finset (Fin n) → Prop) : Prop :=
  ∀ (i : ι) (W : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n),
    states i = W.image (Finset.map e.toEmbedding) →
    ∀ B, Legal W B →
      ∃ (i' : ι) (e' : Fin n ≃ Fin n),
        states i' = (insert B W).image (Finset.map e'.toEmbedding)

/-- Same eligibility predicate as the atomic terminal-colouring framework. -/
def eligible_like {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

theorem reach_extension_list
    (states : ι → Finset (Finset (Fin n)))
    (Legal : Finset (Finset (Fin n)) → Finset (Fin n) → Prop)
    (hstep : legalStepProp states Legal)
    (W0 : Finset (Finset (Fin n)))
    (i0 : ι) (e0 : Fin n ≃ Fin n)
    (hinit : states i0 = W0.image (Finset.map e0.toEmbedding))
    (ws : List (Finset (Fin n)))
    (hlegal : ∀ k (hk : k < ws.length),
      Legal (W0 ∪ (ws.take k).toFinset) ws[k]) :
    ∃ (i : ι) (e : Fin n ≃ Fin n),
      states i = (W0 ∪ ws.toFinset).image (Finset.map e.toEmbedding) := by
  induction ws generalizing W0 i0 e0 with
  | nil =>
      refine ⟨i0, e0, ?_⟩
      simpa using hinit
  | cons x xs ih =>
      have hxlegal : Legal (W0 ∪ ([] : List (Finset (Fin n))).toFinset) x := by
        exact hlegal 0 (by simp)
      have hxlegal' : Legal W0 x := by
        simpa using hxlegal
      obtain ⟨i1, e1, h1⟩ := hstep i0 W0 e0 hinit x hxlegal'
      have htail : ∀ k (hk : k < xs.length),
          Legal ((insert x W0) ∪ (xs.take k).toFinset) xs[k] := by
        intro k hk
        have h := hlegal (k+1) (by simp; omega)
        have htake : (x :: xs).take (k+1) = x :: xs.take k := by
          cases k <;> simp [List.take]
        rw [htake] at h
        have hfin :
            (insert x W0) ∪ (xs.take k).toFinset =
              W0 ∪ (x :: xs.take k).toFinset := by
          ext a
          simp
        simpa [hfin] using h
      obtain ⟨i, e, hfinal⟩ := ih (insert x W0) i1 e1 h1 htail
      refine ⟨i, e, ?_⟩
      have hfin2 :
          (insert x W0) ∪ xs.toFinset = W0 ∪ (x :: xs).toFinset := by
        ext a
        simp
      simpa [hfin2] using hfinal

theorem reach_from_core
    (states : ι → Finset (Finset (Fin n)))
    (Legal : Finset (Finset (Fin n)) → Finset (Fin n) → Prop)
    (hstep : legalStepProp states Legal)
    (core : Finset (Finset (Fin n)))
    (i0 : ι) (e0 : Fin n ≃ Fin n)
    (hinit : states i0 = core.image (Finset.map e0.toEmbedding))
    (ws : List (Finset (Fin n)))
    (hlegal : ∀ k (hk : k < ws.length),
      Legal (core ∪ (ws.take k).toFinset) ws[k]) :
    ∃ (i : ι) (e : Fin n ≃ Fin n),
      states i = (core ∪ ws.toFinset).image (Finset.map e.toEmbedding) :=
  reach_extension_list states Legal hstep core i0 e0 hinit ws hlegal

theorem reach_large_family
    (states : ι → Finset (Finset (Fin n)))
    (Legal : Finset (Finset (Fin n)) → Finset (Fin n) → Prop)
    (hstep : legalStepProp states Legal)
    (Hlarge core : Finset (Finset (Fin n)))
    (i0 : ι) (e0 : Fin n ≃ Fin n)
    (hinit : states i0 = core.image (Finset.map e0.toEmbedding))
    (hcore : core ⊆ Hlarge)
    (hlegal : ∀ W : Finset (Finset (Fin n)), W ⊆ Hlarge →
      ∀ B ∈ Hlarge \ core, B ∉ W → Legal W B) :
    ∃ (i : ι) (e : Fin n ≃ Fin n),
      states i = Hlarge.image (Finset.map e.toEmbedding) := by
  classical
  let ws := (Hlarge \ core).toList
  have hmemws : ∀ A ∈ ws, A ∈ Hlarge \ core := by
    intro A hA
    rw [← Finset.mem_toList]
    exact hA
  have hprefix : ∀ k,
      core ∪ (ws.take k).toFinset ⊆ Hlarge := by
    intro k A hA
    rw [Finset.mem_union, List.mem_toFinset] at hA
    rcases hA with hAcore | hAtake
    · exact hcore hAcore
    · exact (Finset.mem_sdiff.mp (hmemws A (List.mem_of_mem_take hAtake))).1
  have hlegalk : ∀ k (hk : k < ws.length),
      Legal (core ∪ (ws.take k).toFinset) ws[k] := by
    intro k hk
    have hmem : ws[k] ∈ ws := List.getElem_mem hk
    have hnotcore : ws[k] ∉ core :=
      (Finset.mem_sdiff.mp (hmemws ws[k] hmem)).2
    have hnotprefix : ws[k] ∉ (ws.take k).toFinset := by
      intro hx
      rw [List.mem_toFinset] at hx
      rw [List.mem_take_iff_idxOf_lt hmem] at hx
      have hnodup : ws.Nodup := by
        dsimp [ws]
        exact Finset.nodup_toList (Hlarge \ core)
      have hidx : List.idxOf ws[k] ws = k := hnodup.idxOf_getElem k hk
      omega
    have hnotin : ws[k] ∉ core ∪ (ws.take k).toFinset := by
      intro hx
      rw [Finset.mem_union] at hx
      rcases hx with hxcore | hxprefix
      · exact hnotcore hxcore
      · exact hnotprefix hxprefix
    exact hlegal _ (hprefix k) ws[k] (hmemws ws[k] hmem) hnotin
  obtain ⟨i,e,hi⟩ := reach_from_core states Legal hstep core i0 e0 hinit ws hlegalk
  refine ⟨i,e,?_⟩
  have hws : ws.toFinset = Hlarge \ core := by
    exact Finset.toList_toFinset (Hlarge \ core)
  rw [hws, Finset.union_sdiff_of_subset hcore] at hi
  exact hi

/-- Transport a proper completion colouring back along a vertex relabelling. -/
theorem transport_colored_state {n : ℕ}
    (F : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hcol : ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible_like (F.image (Finset.map e.toEmbedding)) A →
      eligible_like (F.image (Finset.map e.toEmbedding)) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible_like F A → eligible_like F B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨c,hc⟩ := hcol
  have included (A : Finset (Fin n)) (hA : eligible_like F A) :
      eligible_like (F.image (Finset.map e.toEmbedding)) (A.map e.toEmbedding) := by
    rcases hA with big | ⟨hcard,hlin⟩
    · exact Or.inl (Finset.mem_image_of_mem _ big)
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        exact hcard
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        rw [← Finset.map_inter, Finset.card_map]
        exact hlin B hB
  refine ⟨fun A => c (A.map e.toEmbedding), ?_⟩
  intro A B hA hB hne hmeet
  exact hc _ _ (included A hA) (included B hB)
    (fun h => hne (Finset.map_injective _ h))
    (by
      rw [← Finset.map_inter]
      exact hmeet.map)


end AnchoredInduction
