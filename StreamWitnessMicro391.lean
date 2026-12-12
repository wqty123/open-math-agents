import E19m.SIStreamOrderStepInterface

namespace E19StreamWitnessMicro391

open E19Atomic E19AtomicMask E19Sat
open E19ScanOrderEnumeration E19SISatStepInterface

def t391 : List Nat := [0, 21, 38, 560, 486]
def t2273 : List Nat := [0, 21, 38, 560, 595, 486]
def t2274 : List Nat := [0, 21, 38, 560, 714, 486]

def permIdentity : Nat := 0xc5a928398a418820
def perm1 : Nat := 0xc5a909398a418820
def perm2 : Nat := 0xc5a928398a209060
def perm3 : Nat := 0xc5a909398a209060
def perm4 : Nat := 0xc5a9283882629060
def perm5 : Nat := 0xc5a9093882629060

def microPerms : List Nat :=
  [permIdentity, perm1, perm2, perm3, perm4, perm5]

def ws391 : List (Nat × List Nat) :=
  [(0, t2273), (1, t2273), (2, t2273), (3, t2273), (4, t2273), (5, t2273), (0, t2274)]

def microNodes : List (List Nat × List (Nat × List Nat)) :=
  [(t391, ws391), (t2273, []), (t2274, [])]

def memMicro (t : List Nat) : Bool :=
  decide (t = t391) || decide (t = t2273) || decide (t = t2274)

set_option maxRecDepth 1000000 in
theorem micro391_hsat :
    satOKSI [] scanStreamCandidateMasks (candCost scanStreamCandidateMasks)
      microPerms memMicro microNodes = true := by
  decide +kernel

theorem micro391_hmem : ∀ t, memMicro t = true → ∃ ws, (t, ws) ∈ microNodes := by
  intro t ht
  unfold memMicro at ht
  rw [Bool.or_eq_true, Bool.or_eq_true] at ht
  rcases ht with ((h | h) | h)
  · rw [decide_eq_true_eq] at h
    subst t
    exact ⟨ws391, by simp [microNodes]⟩
  · rw [decide_eq_true_eq] at h
    subst t
    exact ⟨[], by simp [microNodes]⟩
  · rw [decide_eq_true_eq] at h
    subst t
    exact ⟨[], by simp [microNodes]⟩

theorem micro391_hperm : microPerms.all (permOK 13) = true := by
  decide +kernel



theorem micro391_rows :
    blocksOf [] scanStreamCandidateMasks t391 = [7, 25, 97, 170, 897] := by
  decide +kernel

theorem micro2273_rows :
    blocksOf [] scanStreamCandidateMasks t2273 = [7, 25, 97, 170, 338, 897] := by
  decide +kernel

theorem micro2274_rows :
    blocksOf [] scanStreamCandidateMasks t2274 = [7, 25, 97, 170, 212, 897] := by
  decide +kernel

theorem micro391_scan_step (B : Finset (Fin 13))
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK
      (stateOf [] scanStreamCandidateMasks t391) B) :
    ∃ t', memMicro t' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      stateOf [] scanStreamCandidateMasks t' =
        img e' (insert B (stateOf [] scanStreamCandidateMasks t391)) :=
  E19SIStreamOrderStepInterface.sat_step_streamOrder_representative
    micro391_hsat micro391_hperm micro391_hmem t391 (by decide) B hscan

#print axioms micro391_rows
#print axioms micro391_scan_step
#print axioms micro391_hsat
#print axioms micro391_hmem
#print axioms micro391_hperm

end E19StreamWitnessMicro391
