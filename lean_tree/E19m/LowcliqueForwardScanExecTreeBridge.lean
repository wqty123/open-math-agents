import E19m.LowcliqueForwardScanExecTree
import E19m.LowcliqueForwardSemanticScanTree

/-!
Bridge between computation-only tree-indexed scan chunks and their semantic reflection.
The point of the split is that large data chunks import only the lightweight executable
validator; this adapter proves once that the two recursive consumers are pointwise equal.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E E19BS
open E19LowcliqueForwardFast2 E19LowcliqueForwardReflection E19LowcliqueForwardReplay
open E19LowcliqueForwardSemanticScan E19LowcliqueForwardSemanticScanTree
open E19LowcliqueLegalCompute E19LowcliqueRowTree

namespace E19LowcliqueForwardScanExecTreeBridge

theorem scanActionPermTreeOK_exec_eq :
    E19LowcliqueForwardScanExecTree.scanActionPermTreeOK =
      E19LowcliqueForwardSemanticScanTree.scanActionPermTreeOK := rfl

theorem consumeCertScanPermTree_exec_eq (parentTargets terminalTargets : RowTree)
    (rowP depth cost targetBits : Nat) :
    ∀ sis s,
      E19LowcliqueForwardScanExecTree.consumeCertScanPermTree parentTargets terminalTargets rowP depth cost targetBits sis s =
      E19LowcliqueForwardSemanticScanTree.consumeCertScanPermTree parentTargets terminalTargets rowP depth cost targetBits sis s
  | [], s => rfl
  | si :: sis, s => by
      rcases hg : get s 4 with ⟨a, s1⟩
      rcases hp : get s1 (E19LowcliqueForwardScanExec.certPayloadWidth targetBits a) with ⟨payload, s2⟩
      have hpS : get s1 (E19LowcliqueForwardSemanticScan.certPayloadWidth targetBits a) = (payload, s2) := hp
      simp only [E19LowcliqueForwardScanExecTree.consumeCertScanPermTree,
        E19LowcliqueForwardSemanticScanTree.consumeCertScanPermTree, hg, hp, hpS]
      have ha : E19LowcliqueForwardScanExecTree.scanActionPermTreeOK parentTargets terminalTargets
          (unpackP rowP depth) cost (candAt si) targetBits a payload =
        E19LowcliqueForwardSemanticScanTree.scanActionPermTreeOK parentTargets terminalTargets
          (unpackP rowP depth) cost (candAt si) targetBits a payload := rfl
      rw [ha]
      by_cases hok : E19LowcliqueForwardSemanticScanTree.scanActionPermTreeOK parentTargets terminalTargets
        (unpackP rowP depth) cost (candAt si) targetBits a payload = true
      · rw [if_pos hok, if_pos hok]
        exact consumeCertScanPermTree_exec_eq parentTargets terminalTargets rowP depth cost targetBits sis s2
      · rw [if_neg hok, if_neg hok]

theorem checkRowCertPermTreeR_exec_eq (parentTargets terminalTargets : RowTree)
    (rowP depth targetBits : Nat) (s : BS) :
    E19LowcliqueForwardScanExecTree.checkRowCertPermTreeR parentTargets terminalTargets rowP depth targetBits s =
    E19LowcliqueForwardSemanticScanTree.checkRowCertPermTreeR parentTargets terminalTargets rowP depth targetBits s := by
  unfold E19LowcliqueForwardScanExecTree.checkRowCertPermTreeR E19LowcliqueForwardSemanticScanTree.checkRowCertPermTreeR
  exact consumeCertScanPermTree_exec_eq parentTargets terminalTargets rowP depth
    (costL (unpackP rowP depth)) targetBits
    (legalIndicesC (unpackP rowP depth) (costL (unpackP rowP depth))) s

theorem checkRowCertPermTreeR_exec_accept_iff (parentTargets terminalTargets : RowTree)
    (rowP depth targetBits : Nat) (s : BS) :
    (E19LowcliqueForwardScanExecTree.checkRowCertPermTreeR parentTargets terminalTargets rowP depth targetBits s).1 = true ↔
    (E19LowcliqueForwardSemanticScanTree.checkRowCertPermTreeR parentTargets terminalTargets rowP depth targetBits s).1 = true := by
  rw [checkRowCertPermTreeR_exec_eq parentTargets terminalTargets rowP depth targetBits s]

/-- Endpoint form: a computation-only tree chunk acceptance theorem yields the semantic
child disposition without re-evaluating certificate data in the semantic adapter. -/
theorem childDisposition_of_checkRowCertExecTreeR {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : RowTree}
    (hrepP : ∀ row ∈ rows parentTargets, RepresentedState ι states (stateOfMasks row))
    (hrepT : ∀ row ∈ rows terminalTargets, RepresentedState ι states (stateOfMasks row))
    (rowP depth targetBits : Nat) {s : BS}
    (haccept : (E19LowcliqueForwardScanExecTree.checkRowCertPermTreeR parentTargets terminalTargets rowP depth targetBits s).1 = true)
    (hwf : wfBlocks (unpackP rowP depth) = true)
    {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)}
    (hstate : stateOfMasks (unpackP rowP depth) = img e W)
    (hlegal : Legal W B) :
    ChildDisposition ι states (insert B W) := by
  exact childDisposition_of_checkRowCertPermTreeR states hrepP hrepT rowP depth targetBits
    ((checkRowCertPermTreeR_exec_accept_iff parentTargets terminalTargets rowP depth targetBits s).mp haccept)
    hwf hstate hlegal

theorem checkRowsCertPermTreeR_exec_eq (parentTargets terminalTargets : RowTree)
    (depth targetBits : Nat) :
    ∀ rows s,
      E19LowcliqueForwardScanExecTree.checkRowsCertPermTreeR parentTargets terminalTargets depth targetBits rows s =
      E19LowcliqueForwardSemanticScanTree.checkRowsCertPermTreeR parentTargets terminalTargets depth targetBits rows s
  | [], s => rfl
  | rowP :: rows, s => by
      have hrow := checkRowCertPermTreeR_exec_eq parentTargets terminalTargets rowP depth targetBits s
      rcases hx : E19LowcliqueForwardSemanticScanTree.checkRowCertPermTreeR parentTargets terminalTargets rowP depth targetBits s with ⟨ok, s1⟩
      have hxe : E19LowcliqueForwardScanExecTree.checkRowCertPermTreeR parentTargets terminalTargets rowP depth targetBits s = (ok, s1) := by
        rw [hrow, hx]
      simp only [E19LowcliqueForwardScanExecTree.checkRowsCertPermTreeR,
        E19LowcliqueForwardSemanticScanTree.checkRowsCertPermTreeR, hxe, hx]
      by_cases hok : ok = true
      · rw [if_pos hok, if_pos hok]
        exact checkRowsCertPermTreeR_exec_eq parentTargets terminalTargets depth targetBits rows s1
      · rw [if_neg hok, if_neg hok]

theorem checkRowsCertPermTreeR_exec_accept_iff (parentTargets terminalTargets : RowTree)
    (depth targetBits : Nat) (rows : List Nat) (s : BS) :
    (E19LowcliqueForwardScanExecTree.checkRowsCertPermTreeR parentTargets terminalTargets depth targetBits rows s).1 = true ↔
    (E19LowcliqueForwardSemanticScanTree.checkRowsCertPermTreeR parentTargets terminalTargets depth targetBits rows s).1 = true := by
  rw [checkRowsCertPermTreeR_exec_eq parentTargets terminalTargets depth targetBits rows s]

/-- Multi-row extraction: each accepted row scan gives completion-relative child
dispositions for every legal insertion into that row. -/
theorem childDispositions_of_checkRowsCertExecTreeR {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : RowTree}
    (hrepP : ∀ row ∈ rows parentTargets, RepresentedState ι states (stateOfMasks row))
    (hrepT : ∀ row ∈ rows terminalTargets, RepresentedState ι states (stateOfMasks row))
    (depth targetBits : Nat) (rowsP : List Nat) (s : BS)
    (haccept : (E19LowcliqueForwardScanExecTree.checkRowsCertPermTreeR parentTargets terminalTargets depth targetBits rowsP s).1 = true)
    (hwfrows : ∀ rowP ∈ rowsP, wfBlocks (unpackP rowP depth) = true) :
    ∀ rowP ∈ rowsP, ∀ {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)},
      stateOfMasks (unpackP rowP depth) = img e W → Legal W B →
      ChildDisposition ι states (insert B W) := by
  induction rowsP generalizing s with
  | nil =>
      intro rowP hmem
      simp at hmem
  | cons rowP rows ih =>
      intro rj hmem e W B hstate hlegal
      rcases hcr : E19LowcliqueForwardScanExecTree.checkRowCertPermTreeR parentTargets terminalTargets rowP depth targetBits s with ⟨ok, s1⟩
      simp only [E19LowcliqueForwardScanExecTree.checkRowsCertPermTreeR, hcr] at haccept
      by_cases hr : ok = true
      · rw [if_pos hr] at haccept
        rcases List.mem_cons.mp hmem with hh | hrj
        · subst rj
          have hrrow : (E19LowcliqueForwardScanExecTree.checkRowCertPermTreeR parentTargets terminalTargets rowP depth targetBits s).1 = true := by
            rw [hcr]
            exact hr
          exact childDisposition_of_checkRowCertExecTreeR states hrepP hrepT rowP depth targetBits hrrow
            (hwfrows rowP (by simp)) hstate hlegal
        · exact ih s1 haccept (fun x hx => hwfrows x (List.mem_cons_of_mem rowP hx)) rj hrj hstate hlegal
      · rw [if_neg hr] at haccept
        simp at haccept


#print axioms childDisposition_of_checkRowCertExecTreeR
#print axioms consumeCertScanPermTree_exec_eq
#print axioms childDispositions_of_checkRowsCertExecTreeR

end E19LowcliqueForwardScanExecTreeBridge
