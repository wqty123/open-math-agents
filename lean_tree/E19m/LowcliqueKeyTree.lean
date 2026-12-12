import E19m.LowcliquePackReflection

/-!
Index-keyed packed-row catalog trees.

Only numeric keys are stored.  This avoids kernel/elaborator duplication of large mask-row
literals in computation-only scan chunks; exact row meaning is supplied separately to the
semantic adapter.
-/

open E19Sat

namespace E19LowcliqueKeyTree

inductive KeyTree where
  | empty : KeyTree
  | node (idx key : Nat) (left right : KeyTree) : KeyTree
deriving Repr

def lookup : KeyTree → Nat → Option Nat
  | .empty, _ => none
  | .node j key left right, i =>
    if i = j then some key
    else if i < j then lookup left i
    else lookup right i

open E19LowcliquePackReflection E19LowcliquePermMaskReflection E19LowcliqueForwardFast2


/-- Canonical packed row validation: the key unpacks to a well-formed row and repacks
to itself. -/
def keyRowCanonicalOK (depth key : Nat) : Bool :=
  let row := unpackP key depth
  wfBlocks row && decide (key = packL row)

theorem keyRowCanonicalOK_keyed {depth key : Nat}
    (h : keyRowCanonicalOK depth key = true) :
    keyedRowOK depth key (unpackP key depth) = true := by
  simp only [keyRowCanonicalOK, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [keyedRowOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨length_unpackP key depth, h.1⟩, h.2⟩

/-- Validate every key stored in a key tree at a fixed row depth. -/
def keyTreeRowsOK (depth : Nat) : KeyTree → Bool
  | .empty => true
  | .node _ key left right =>
    keyRowCanonicalOK depth key && keyTreeRowsOK depth left && keyTreeRowsOK depth right

theorem keyTreeRowsOK_sound {depth : Nat} :
    ∀ {t : KeyTree}, keyTreeRowsOK depth t = true →
      ∀ {idx key}, lookup t idx = some key → keyRowCanonicalOK depth key = true
  | .empty, _, _, _, hlu => by simp [lookup] at hlu
  | .node j key left right, ht, idx, key', hlu => by
      simp only [keyTreeRowsOK, Bool.and_eq_true] at ht
      rcases ht with ⟨⟨hkey, hleft⟩, hright⟩
      unfold lookup at hlu
      by_cases hij : idx = j
      · rw [if_pos hij] at hlu
        cases hlu
        exact hkey
      · rw [if_neg hij] at hlu
        by_cases hlt : idx < j
        · rw [if_pos hlt] at hlu
          exact keyTreeRowsOK_sound hleft hlu
        · rw [if_neg hlt] at hlu
          exact keyTreeRowsOK_sound hright hlu

#print axioms keyTreeRowsOK_sound

/-- Positive permutation witness validated against a packed row key. -/
def isoLookupKeyFastPermOK (targets : KeyTree) (idx w added : Nat) (parent : List Nat) : Bool :=
  match lookup targets idx with
  | some key => isoRowKeyFastPermOK w added parent key
  | none => false

end E19LowcliqueKeyTree
