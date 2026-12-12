import E19m.LowcliqueForwardSemanticScanPerm
import E19m.LowcliqueForwardScanExec

/-!
Bridge from computation-only scan chunks to the reflected semantic scan.

The action validators are definitionally equal after the shared `ChildEvidence` refactor.
Only the recursive stream consumers need a pointwise induction because they are distinct
recursive constants in the lightweight and semantic namespaces.
-/

open E19BS E19Sat E19LowcliqueForwardFast2 E19LowcliqueLegalCompute
open E19E2E E19LowcliqueForwardReflection E19LowcliqueForwardReplay E19LowcliqueForwardSemanticScan E19LowcliqueForwardSemanticScanPerm E19LowcliqueForwardScanExec

namespace E19LowcliqueForwardScanExecBridge

theorem scanActionPermOK_exec_eq :
    E19LowcliqueForwardScanExec.scanActionPermOK =
      E19LowcliqueForwardSemanticScanPerm.scanActionPermOK := rfl

theorem consumeCertScanPerm_exec_eq (parentTargets terminalTargets : List (List Nat))
    (rowP depth cost targetBits : Nat) :
    ∀ sis s,
      E19LowcliqueForwardScanExec.consumeCertScanPerm parentTargets terminalTargets rowP depth cost targetBits sis s =
      E19LowcliqueForwardSemanticScanPerm.consumeCertScanPerm parentTargets terminalTargets rowP depth cost targetBits sis s
  | [], s => rfl
  | si :: sis, s => by
      rcases hg : get s 4 with ⟨a, s1⟩
      rcases hp : get s1 (E19LowcliqueForwardScanExec.certPayloadWidth targetBits a) with ⟨payload, s2⟩
      have hpS : get s1 (E19LowcliqueForwardSemanticScan.certPayloadWidth targetBits a) = (payload, s2) := hp
      simp only [E19LowcliqueForwardScanExec.consumeCertScanPerm,
        E19LowcliqueForwardSemanticScanPerm.consumeCertScanPerm, hg, hp, hpS]
      have ha : E19LowcliqueForwardScanExec.scanActionPermOK parentTargets terminalTargets
          (unpackP rowP depth) (candAt si) targetBits a payload =
        E19LowcliqueForwardSemanticScanPerm.scanActionPermOK parentTargets terminalTargets
          (unpackP rowP depth) (candAt si) targetBits a payload := rfl
      rw [ha]
      by_cases hok : E19LowcliqueForwardSemanticScanPerm.scanActionPermOK parentTargets terminalTargets
        (unpackP rowP depth) (candAt si) targetBits a payload = true
      · rw [if_pos hok, if_pos hok]
        exact consumeCertScanPerm_exec_eq parentTargets terminalTargets rowP depth cost targetBits sis s2
      · rw [if_neg hok, if_neg hok]

theorem consumeCertScanPerm_exec_accept_iff (parentTargets terminalTargets : List (List Nat))
    (rowP depth cost targetBits : Nat) (sis : List Nat) (s : BS) :
    (E19LowcliqueForwardScanExec.consumeCertScanPerm parentTargets terminalTargets rowP depth cost targetBits sis s).1 = true ↔
    (E19LowcliqueForwardSemanticScanPerm.consumeCertScanPerm parentTargets terminalTargets rowP depth cost targetBits sis s).1 = true := by
  rw [consumeCertScanPerm_exec_eq parentTargets terminalTargets rowP depth cost targetBits sis s]

theorem checkRowCertPermR_exec_eq (parentTargets terminalTargets : List (List Nat))
    (rowP depth targetBits : Nat) (s : BS) :
    E19LowcliqueForwardScanExec.checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s =
    E19LowcliqueForwardSemanticScanPerm.checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s := by
  unfold E19LowcliqueForwardScanExec.checkRowCertPermR E19LowcliqueForwardSemanticScanPerm.checkRowCertPermR
  exact consumeCertScanPerm_exec_eq parentTargets terminalTargets rowP depth
    (costL (unpackP rowP depth)) targetBits
    (legalIndicesC (unpackP rowP depth) (costL (unpackP rowP depth))) s

theorem checkRowCertPermR_exec_accept_iff (parentTargets terminalTargets : List (List Nat))
    (rowP depth targetBits : Nat) (s : BS) :
    (E19LowcliqueForwardScanExec.checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s).1 = true ↔
    (E19LowcliqueForwardSemanticScanPerm.checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s).1 = true := by
  rw [checkRowCertPermR_exec_eq parentTargets terminalTargets rowP depth targetBits s]

/-- Endpoint form: a computation-only chunk acceptance theorem yields the semantic child
disposition without re-evaluating certificate data in the semantic adapter. -/
theorem childDisposition_of_checkRowCertExecR {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : List (List Nat)}
    (hrepP : ∀ row ∈ parentTargets, RepresentedState ι states (stateOfMasks row))
    (hrepT : ∀ row ∈ terminalTargets, RepresentedState ι states (stateOfMasks row))
    (rowP depth targetBits : Nat) {s : BS}
    (haccept : (E19LowcliqueForwardScanExec.checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s).1 = true)
    (hwf : wfBlocks (unpackP rowP depth) = true)
    {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)}
    (hstate : stateOfMasks (unpackP rowP depth) = img e W)
    (hlegal : Legal W B) :
    ChildDisposition ι states (insert B W) := by
  exact childDisposition_of_checkRowCertPermR states hrepP hrepT rowP depth targetBits
    ((checkRowCertPermR_exec_accept_iff parentTargets terminalTargets rowP depth targetBits s).mp haccept)
    hwf hstate hlegal

theorem checkRowsCertPermR_exec_eq (parentTargets terminalTargets : List (List Nat))
    (depth targetBits : Nat) :
    ∀ rows s,
      E19LowcliqueForwardScanExec.checkRowsCertPermR parentTargets terminalTargets depth targetBits rows s =
      E19LowcliqueForwardSemanticScanPerm.checkRowsCertPermR parentTargets terminalTargets depth targetBits rows s
  | [], s => rfl
  | rowP :: rows, s => by
      have hrow := checkRowCertPermR_exec_eq parentTargets terminalTargets rowP depth targetBits s
      rcases hx : E19LowcliqueForwardSemanticScanPerm.checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s with ⟨ok, s1⟩
      have hxe : E19LowcliqueForwardScanExec.checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s = (ok, s1) := by
        rw [hrow, hx]
      simp only [E19LowcliqueForwardScanExec.checkRowsCertPermR,
        E19LowcliqueForwardSemanticScanPerm.checkRowsCertPermR, hxe, hx]
      by_cases hok : ok = true
      · rw [if_pos hok, if_pos hok]
        exact checkRowsCertPermR_exec_eq parentTargets terminalTargets depth targetBits rows s1
      · rw [if_neg hok, if_neg hok]

theorem checkRowsCertPermR_exec_accept_iff (parentTargets terminalTargets : List (List Nat))
    (depth targetBits : Nat) (rows : List Nat) (s : BS) :
    (E19LowcliqueForwardScanExec.checkRowsCertPermR parentTargets terminalTargets depth targetBits rows s).1 = true ↔
    (E19LowcliqueForwardSemanticScanPerm.checkRowsCertPermR parentTargets terminalTargets depth targetBits rows s).1 = true := by
  rw [checkRowsCertPermR_exec_eq parentTargets terminalTargets depth targetBits rows s]


/-- Multi-row extraction: each accepted row scan gives completion-relative child
dispositions for every legal insertion into that row. -/
theorem childDispositions_of_checkRowsCertExecR {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : List (List Nat)}
    (hrepP : ∀ row ∈ parentTargets, RepresentedState ι states (stateOfMasks row))
    (hrepT : ∀ row ∈ terminalTargets, RepresentedState ι states (stateOfMasks row))
    (depth targetBits : Nat) (rows : List Nat) (s : BS)
    (haccept : (E19LowcliqueForwardScanExec.checkRowsCertPermR parentTargets terminalTargets depth targetBits rows s).1 = true)
    (hwfrows : ∀ rowP ∈ rows, wfBlocks (unpackP rowP depth) = true) :
    ∀ rowP ∈ rows, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP depth) = img e W → Legal W B →
      ChildDisposition ι states (insert B W) := by
  induction rows generalizing s with
  | nil =>
      intro rowP hmem
      simp at hmem
  | cons rowP rows ih =>
      intro rj hmem e W B hstate hlegal
      rcases hcr : E19LowcliqueForwardScanExec.checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s with ⟨ok, s1⟩
      simp only [E19LowcliqueForwardScanExec.checkRowsCertPermR, hcr] at haccept
      by_cases hr : ok = true
      · rw [if_pos hr] at haccept
        rcases List.mem_cons.mp hmem with hh | hrj
        · subst rj
          have hrrow : (E19LowcliqueForwardScanExec.checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s).1 = true := by
            rw [hcr]
            exact hr
          exact childDisposition_of_checkRowCertExecR states hrepP hrepT rowP depth targetBits hrrow
            (hwfrows rowP (by simp)) hstate hlegal
        · exact ih s1 haccept (fun x hx => hwfrows x (List.mem_cons_of_mem rowP hx)) rj hrj hstate hlegal
      · rw [if_neg hr] at haccept
        simp at haccept


#print axioms childDisposition_of_checkRowCertExecR
#print axioms childDispositions_of_checkRowsCertExecR
#print axioms consumeCertScanPerm_exec_eq

end E19LowcliqueForwardScanExecBridge
