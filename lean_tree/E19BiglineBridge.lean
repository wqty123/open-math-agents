import E19m.Sat
import BiglineFamilyBasic
import PermutationAction
import Mathlib.Tactic.NormNum

namespace E19BiglineBridge

open BiglineFamilyBasic PermutationAction E19Sat

theorem lineCost_eq_costof_of_size_range (L : Finset (Fin 13))
    (h3 : 3 ≤ L.card) (h5 : L.card ≤ 5) :
    lineCost L = costof L.card := by
  have hc : L.card = 3 ∨ L.card = 4 ∨ L.card = 5 := by omega
  rcases hc with h | h | h <;> (unfold lineCost costof; rw [h]; norm_num)

theorem familyCost_eq_costF (F : Finset (Finset (Fin 13))) (h : SizeRange F) :
    familyCost F = costF F := by
  unfold familyCost costF
  apply Finset.sum_congr rfl
  intro L hL
  exact lineCost_eq_costof_of_size_range L (h L hL).1 (h L hL).2

theorem permLine_eq_map (e : Fin 13 ≃ Fin 13) (L : Finset (Fin 13)) :
    permLine e L = L.map e.toEmbedding := by
  rw [Finset.map_eq_image]
  apply Finset.image_congr
  intro x hx
  rfl

theorem permFamily_eq_img (e : Fin 13 ≃ Fin 13) (F : Finset (Finset (Fin 13))) :
    permFamily e F = img e F := by
  unfold permFamily img
  apply Finset.image_congr
  intro L hL
  exact permLine_eq_map e L

#print axioms familyCost_eq_costF
#print axioms permFamily_eq_img

end E19BiglineBridge
