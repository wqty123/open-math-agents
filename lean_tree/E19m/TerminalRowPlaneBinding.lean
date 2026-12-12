import E19m.PlaneGeometryBridge
import E19m.Sat

/-!
# Binding fixed-width terminal row planes to decoded large-row families

Terminal leaves store eleven row planes even when a state has fewer large rows.  Padding
rows are all-zero bitplanes and therefore decode to the empty line.  They must be removed
before comparing with the canonical large family; otherwise every padded lane would spuriously
contain `∅`.  This file isolates that row-binding correction.
-/

namespace E19TerminalRowPlaneBinding

open E19PlaneGeometry E19AtomicMask

/-- Decode only rows whose lane-local plane set is nonempty.  Zero padding rows are inactive. -/
def activeFamilyAt {n : ℕ} (rowplanes : Fin n → Fin 13 → Nat) (lane : Nat) :
    Finset (Finset (Fin 13)) :=
  (Finset.univ.filter fun i => planeSet (rowplanes i) lane ≠ ∅).image fun i =>
    planeSet (rowplanes i) lane

theorem image_filter_ne_empty_erase {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    (s.filter fun a => f a ≠ ∅).image f = (s.image f).erase ∅ := by
  ext B
  constructor
  · intro hB
    rw [Finset.mem_image] at hB
    obtain ⟨a,ha,rfl⟩ := hB
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_erase]
    exact ⟨ha.2, Finset.mem_image.mpr ⟨a,ha.1,rfl⟩⟩
  · intro hB
    rw [Finset.mem_erase] at hB
    rw [Finset.mem_image] at hB
    obtain ⟨hne,a,ha,rfl⟩ := hB
    rw [Finset.mem_image]
    exact ⟨a, by rw [Finset.mem_filter]; exact ⟨ha,hne⟩, rfl⟩

/-- At one lane, row-plane bits matching a row mask exactly reflect to the decoded row. -/
theorem planeSet_eq_decode_of_rowMatch {n : ℕ}
    (rowplanes : Fin n → Fin 13 → Nat) (rowmask : Fin n → Nat) (lane : Nat)
    (hmatch : ∀ i x, (rowplanes i x).testBit lane = (rowmask i).testBit x.val)
    (i : Fin n) :
    planeSet (rowplanes i) lane = decode 13 (rowmask i) := by
  ext x
  rw [mem_planeSet]
  unfold decode
  rw [Finset.mem_filter]
  simp [hmatch i x]

/-- Width-parallel row equality binds active terminal row planes to the decoded row-mask
family, with all empty padding rows erased. -/
theorem activeFamilyAt_eq_filter_decode_of_rowMatch {n : ℕ}
    (rowplanes : Fin n → Fin 13 → Nat) (rowmask : Fin n → Nat) (lane : Nat)
    (hmatch : ∀ i x, (rowplanes i x).testBit lane = (rowmask i).testBit x.val) :
    activeFamilyAt rowplanes lane =
      (Finset.univ.filter fun i => decode 13 (rowmask i) ≠ ∅).image fun i =>
        decode 13 (rowmask i) := by
  ext B
  constructor
  · intro hB
    rw [activeFamilyAt, Finset.mem_image] at hB
    obtain ⟨i,hi,rfl⟩ := hB
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_image]
    refine ⟨i,?_,(planeSet_eq_decode_of_rowMatch rowplanes rowmask lane hmatch i).symm⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i,?_⟩
    rw [← planeSet_eq_decode_of_rowMatch rowplanes rowmask lane hmatch i]
    exact hi.2
  · intro hB
    rw [Finset.mem_image] at hB
    obtain ⟨i,hi,rfl⟩ := hB
    rw [Finset.mem_filter] at hi
    rw [activeFamilyAt, Finset.mem_image]
    refine ⟨i,?_,planeSet_eq_decode_of_rowMatch rowplanes rowmask lane hmatch i⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i,?_⟩
    rw [planeSet_eq_decode_of_rowMatch rowplanes rowmask lane hmatch i]
    exact hi.2

/-- Equivalently, padding rows contribute only the erased empty line. -/
theorem activeFamilyAt_eq_erase_decode_of_rowMatch {n : ℕ}
    (rowplanes : Fin n → Fin 13 → Nat) (rowmask : Fin n → Nat) (lane : Nat)
    (hmatch : ∀ i x, (rowplanes i x).testBit lane = (rowmask i).testBit x.val) :
    activeFamilyAt rowplanes lane =
      (Finset.univ.image fun i => decode 13 (rowmask i)).erase ∅ := by
  rw [activeFamilyAt_eq_filter_decode_of_rowMatch rowplanes rowmask lane hmatch]
  exact image_filter_ne_empty_erase Finset.univ fun i => decode 13 (rowmask i)

#print axioms activeFamilyAt_eq_erase_decode_of_rowMatch

end E19TerminalRowPlaneBinding
