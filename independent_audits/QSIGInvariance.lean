import E19m.WeightedGoodIso

open Finset E19Atomic E19AtomicMask E19Sat
open E19WeightedDegreeDeletion

namespace E19QsigInvariance

abbrev Fam := Finset (Finset (Fin 13))

/-- Neighborhood degree sum used by the middle-route exact child-max key. -/
def codeg (W : Fam) (x : Fin 13) : ℕ :=
  ∑ U ∈ W, if x ∈ U then ∑ y ∈ U.erase x, deg W y else 0

theorem codeg_img (e : Fin 13 ≃ Fin 13) (W : Fam) (x : Fin 13) :
    codeg (img e W) x = codeg W (e.symm x) := by
  unfold codeg img
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro U hU
    by_cases hx : e.symm x ∈ U
    · have hx' : x ∈ U.map e.toEmbedding := by
        rw [Finset.mem_map]
        exact ⟨e.symm x,hx,by simp⟩
      rw [if_pos hx', if_pos hx]
      have herase : (U.erase (e.symm x)).map e.toEmbedding = (U.map e.toEmbedding).erase x := by
        rw [Finset.map_erase]
        simp
      rw [← herase]
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro y hy
      rw [E19WeightedGoodIso.deg_img]
      simp
    · have hx' : x ∉ U.map e.toEmbedding := by
        intro hm
        rw [Finset.mem_map] at hm
        obtain ⟨y,hy,hyx⟩ := hm
        have hout : e y = e (e.symm x) := by
          simpa using hyx
        have : y = e.symm x := e.injective hout
        exact hx (this ▸ hy)
      rw [if_neg hx', if_neg hx]
  · intro a ha b hb h
    exact Finset.map_injective _ h

/-- Sum of squared neighborhood degrees over one line. -/
def qsec (W : Fam) (B : Finset (Fin 13)) : ℕ :=
  ∑ x ∈ B, codeg W x ^ 2

theorem qsec_img (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13)) :
    qsec (img e W) (B.map e.toEmbedding) = qsec W B := by
  unfold qsec
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x hx
  rw [codeg_img]
  simp

/-- The exact middle-route numeric key, packed lexicographically only conceptually:
primary weighted degree sum first, squared-codegree sum second. -/
def qprimary (W : Fam) (B : Finset (Fin 13)) : ℕ :=
  sigW (fun n => 5*n) W B

theorem qprimary_img (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13)) :
    qprimary (img e W) (B.map e.toEmbedding) = qprimary W B := by
  unfold qprimary
  exact E19WeightedGoodIso.sigW_img (fun n => 5*n) e W B

#print axioms codeg_img
#print axioms qsec_img
#print axioms qprimary_img

end E19QsigInvariance
