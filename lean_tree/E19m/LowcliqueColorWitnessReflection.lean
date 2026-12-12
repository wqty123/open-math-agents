import E19m.LowcliqueForwardReflection
import E19m.LowcliqueForwardFast2
import Mathlib.Data.List.Enum

open Finset E19Atomic E19AtomicMask E19Sat E19E2E
open E19LowcliqueForwardReflection

namespace E19LowcliqueColorWitnessReflection

theorem bool_and2_true {x y : Bool} (h : (x && y) = true) :
    x = true ∧ y = true := by
  simpa only [Bool.and_eq_true] using h

theorem wfBlocks_bounds_local {row : List Nat} (hwf : wfBlocks row = true) :
    ∀ m ∈ row, m < 8192 := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  exact hwf.1

theorem wfBlocks_nodup_local {row : List Nat} (hwf : wfBlocks row = true) :
    row.Nodup := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  exact hwf.2

theorem decode_inj_on_row_local {row : List Nat}
    (hb : ∀ m ∈ row, m < 8192) :
    Set.InjOn (decode 13) (row.toFinset : Set Nat) := by
  intro x hx y hy hxy
  have hxb := hb x (List.mem_toFinset.mp hx)
  have hyb := hb y (List.mem_toFinset.mp hy)
  have henc : encode (decode 13 x) = encode (decode 13 y) := congrArg encode hxy
  rw [encode_decode hxb, encode_decode hyb] at henc
  exact henc

theorem length_stateOfMasks_of_wf_local {row : List Nat} (hwf : wfBlocks row = true) :
    row.length = (stateOfMasks row).card := by
  classical
  have hb := wfBlocks_bounds_local hwf
  have hnd := wfBlocks_nodup_local hwf
  rw [stateOfMasks_eq_image, Finset.card_image_of_injOn (decode_inj_on_row_local hb),
    List.toFinset_card_of_nodup hnd]

theorem costL_stateOfMasks_of_wf_local {row : List Nat} (hwf : wfBlocks row = true) :
    costL row = E19Sat.costF (stateOfMasks row) := by
  rw [stateOfMasks_eq_image]
  exact E19Sat.costL_eq hwf

/-- Soundness of the direct packed color witness: color `col3 packed i` is assigned
to the `i`th sorted row block.  Only the positive direction is needed. -/
theorem colorWitnessOK_sound_wf {q : List Nat} {k packed : Nat}
    (hwf : wfBlocks q = true)
    (h : E19LowcliqueForwardFast2.colorWitnessOK q k packed = true) :
    ColorableK (stateOfMasks q) k := by
  classical
  simp only [wfBlocks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
  rcases hwf with ⟨bound, hnodup⟩
  rcases bool_and2_true h with ⟨hk5, hrest⟩
  have hallinfo : ∀ x ∈ q.zipIdx,
      (decide (E19LowcliqueForwardFast2.col3 packed x.2 < k) &&
        (q.zipIdx.all fun y =>
          q.zipIdx.all fun bj =>
            decide (y.2 = bj.2) || ((y.1 &&& bj.1) == 0) ||
              decide (E19LowcliqueForwardFast2.col3 packed y.2 ≠ E19LowcliqueForwardFast2.col3 packed bj.2))) = true :=
    List.all_eq_true.mp hrest
  have bound13 : ∀ u ∈ q, u < 2^13 := by
    intro u hu
    exact bound u hu
  have color_lt (A : stateOfMasks q) :
      E19LowcliqueForwardFast2.col3 packed (q.idxOf (encode A.1)) < k := by
    obtain ⟨u, hu, huA⟩ := mem_stateOfMasks.mp A.2
    have hmem : encode A.1 ∈ q := by
      rw [← huA, encode_decode (bound13 u hu)]
      exact hu
    have hi : q.idxOf (encode A.1) < q.length := List.idxOf_lt_length_iff.mpr hmem
    have allidx := (List.forall_mem_zipIdx'.mp hallinfo) (q.idxOf (encode A.1)) hi
    exact of_decide_eq_true (bool_and2_true allidx).1
  let c : stateOfMasks q → Fin k := fun A =>
    ⟨E19LowcliqueForwardFast2.col3 packed (q.idxOf (encode A.1)), color_lt A⟩
  refine ⟨c, ?_⟩
  intro A B hne hinter hceq
  obtain ⟨ua, hua, huaA⟩ := mem_stateOfMasks.mp A.2
  obtain ⟨ub, hub, hubB⟩ := mem_stateOfMasks.mp B.2
  have hmemA : encode A.1 ∈ q := by
    rw [← huaA, encode_decode (bound13 ua hua)]
    exact hua
  have hmemB : encode B.1 ∈ q := by
    rw [← hubB, encode_decode (bound13 ub hub)]
    exact hub
  let i := q.idxOf (encode A.1)
  let j := q.idxOf (encode B.1)
  have hi : i < q.length := List.idxOf_lt_length_iff.mpr hmemA
  have hj : j < q.length := List.idxOf_lt_length_iff.mpr hmemB
  have hqA : q[i] = encode A.1 := List.getElem_idxOf hi
  have hqB : q[j] = encode B.1 := List.getElem_idxOf hj
  have hpouterinfo := (List.forall_mem_zipIdx'.mp hallinfo) i hi
  have hpinners := (bool_and2_true hpouterinfo).2
  have hpinnerall : ∀ y ∈ q.zipIdx,
      (q.zipIdx.all fun bj =>
        decide (y.2 = bj.2) || ((y.1 &&& bj.1) == 0) ||
          decide (E19LowcliqueForwardFast2.col3 packed y.2 ≠ E19LowcliqueForwardFast2.col3 packed bj.2)) = true :=
    List.all_eq_true.mp hpinners
  have hpouter0 := (List.forall_mem_zipIdx'.mp hpinnerall) i hi
  have hpouter : (∀ x ∈ q.zipIdx,
      (decide (i = x.2) || ((q[i] &&& x.1) == 0) ||
        decide (E19LowcliqueForwardFast2.col3 packed i ≠ E19LowcliqueForwardFast2.col3 packed x.2)) = true) := by
    exact List.all_eq_true.mp hpouter0
  have hpj0 := (List.forall_mem_zipIdx'.mp hpouter) j hj
  rw [hqA, hqB] at hpj0
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hpj0
  have hcolors : E19LowcliqueForwardFast2.col3 packed i =
      E19LowcliqueForwardFast2.col3 packed j := by
    exact congrArg Fin.val hceq
  rcases hpj0 with hfirst | hcne
  · rcases hfirst with hij | hdisj
    · have hABenc : encode A.1 = encode B.1 := (List.idxOf_inj hmemA).mp hij
      exact hne (Subtype.ext (encode_injective hABenc))
    · have hzero : (encode A.1 &&& encode B.1) ≠ 0 :=
        (inter_nonzero_iff A.1 B.1).mpr hinter
      exact hzero hdisj
  · exact hcne hcolors


/-- The direct packed low-color witness is a valid chromatic-horizon prune. -/
theorem lowColorDirectWitnessOK_not_forwardViable {row : List Nat} {cost packed : Nat}
    (hwf : wfBlocks row = true)
    (hcost : E19Sat.costF (stateOfMasks row) = cost)
    (hlen : row.length = (stateOfMasks row).card)
    (h : E19LowcliqueForwardFast2.lowColorDirectWitnessOK row cost packed = true) :
    ¬ ForwardGeneratorViable (stateOfMasks row) := by
  classical
  simp only [E19LowcliqueForwardFast2.lowColorDirectWitnessOK, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hr, hwit⟩ := h
  have hcap : min (11 - row.length) ((23 - cost) / 2) = remainingCapacity (stateOfMasks row) := by
    rw [remainingCapacity, hlen, hcost]
  rw [hcap] at hr hwit
  exact not_forwardGeneratorViable_of_lowColorable hr (colorWitnessOK_sound_wf hwf hwit)

theorem lowColorDirectWitnessOK_not_forwardViable_wf {row : List Nat} {packed : Nat}
    (hwf : wfBlocks row = true)
    (h : E19LowcliqueForwardFast2.lowColorDirectWitnessOK row (costL row) packed = true) :
    ¬ ForwardGeneratorViable (stateOfMasks row) := by
  exact lowColorDirectWitnessOK_not_forwardViable hwf (costL_stateOfMasks_of_wf_local hwf).symm
    (length_stateOfMasks_of_wf_local hwf) h

#print axioms colorWitnessOK_sound_wf
#print axioms lowColorDirectWitnessOK_not_forwardViable_wf

end E19LowcliqueColorWitnessReflection
