import E19m.Mod
import SplitCertificateCompute

/-!
Semantic soundness for the pure split-certificate checker.
-/

namespace SplitCertSoundness

open Finset
open scoped Classical
open E19AtomicMask
open SplitCert

/-- Completion family represented by a split certificate. -/
def completionFamily (n : Nat) (blocks : List Nat) : Finset (Finset (Fin n)) :=
  (completionLines n blocks).toFinset.image (decode n)

/-- Hindman splitness on `Fin n`, using positive positions `i.val+1`. -/
def SplitFin {n : Nat} (A : Finset (Fin n)) (c : Nat) : Prop :=
  (∀ i ∈ A, i.val + 1 ≤ c) ∨ (∀ i ∈ A, c < i.val + 1)

/-- Color assigned by the certificate, canonicalized through the finset encoding. -/
def certColor (lines colors : List Nat) {n : Nat} (A : Finset (Fin n)) : Nat :=
  let i := lines.idxOf (encode A)
  if h : i < colors.length then colors[i]'h else 0

theorem mem_positions1 (n m x : Nat) :
    x ∈ positions1 n m ↔ ∃ i < n, m.testBit i = true ∧ x = i + 1 := by
  unfold positions1
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hb⟩, rfl⟩
    exact ⟨i, hi, hb, rfl⟩
  · rintro ⟨i, hi, hb, rfl⟩
    exact ⟨i, ⟨hi, hb⟩, rfl⟩

theorem mem_positions1_encode {n : Nat} (A : Finset (Fin n)) (x : Nat) :
    x ∈ positions1 n (encode A) ↔ ∃ i ∈ A, x = i.val + 1 := by
  rw [mem_positions1]
  constructor
  · rintro ⟨i,hi,hb,rfl⟩
    refine ⟨⟨i,hi⟩,?_,rfl⟩
    exact (testBit_encode A ⟨i,hi⟩).mp hb
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i.val,i.isLt,(testBit_encode A i).mpr hi,rfl⟩

theorem properColoring_spec {ncolors : Nat} {lines : List (Nat × Nat)}
    (h : properColoring ncolors lines = true) :
    ∀ x ∈ lines, ∀ y ∈ lines, x.1 ≠ y.1 → (x.1 &&& y.1) ≠ 0 → x.2 ≠ y.2 := by
  simp only [properColoring, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  intro x hx y hy hxy hinter
  exact ((h x hx y hy).resolve_right hinter).resolve_left hxy

theorem splitMask_spec {n m c : Nat} (h : splitMask n m c = true) :
    (∀ x ∈ positions1 n m, x ≤ c) ∨ (∀ x ∈ positions1 n m, c < x) := by
  simp only [splitMask, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem certColor_eq_of_mem {lines colors : List Nat} {n : Nat}
    (hlen : colors.length = lines.length)
    {m : Nat} {A : Finset (Fin n)}
    (hm : m ∈ lines) (hA : encode A = m) :
    certColor lines colors A = colors[lines.idxOf m]'(by
      have hlt : lines.idxOf m < lines.length := List.idxOf_lt_length_iff.mpr hm
      omega) := by
  have hlt : lines.idxOf m < lines.length := List.idxOf_lt_length_iff.mpr hm
  have hltc : lines.idxOf m < colors.length := by omega
  unfold certColor
  simp [hA, hltc]

theorem zip_pair_mem {lines colors : List Nat} {m : Nat}
    (hlen : colors.length = lines.length) (hm : m ∈ lines) :
    (m, colors[lines.idxOf m]'(by
      have hlt : lines.idxOf m < lines.length := List.idxOf_lt_length_iff.mpr hm
      omega)) ∈ lines.zip colors := by
  have hlt : lines.idxOf m < lines.length := List.idxOf_lt_length_iff.mpr hm
  have hltc : lines.idxOf m < colors.length := by omega
  have hzip : lines.idxOf m < (lines.zip colors).length := by simp [hlen, hlt]
  apply List.mem_iff_getElem.mpr
  refine ⟨lines.idxOf m, hzip, ?_⟩
  rw [List.getElem_zip]
  have hmval : lines[lines.idxOf m]'hlt = m := List.getElem_idxOf hlt
  ext <;> simp [hmval]


/-- Soundness of the computational split-certificate checker: a true certificate yields a
proper pointwise-split coloring of its completion family. -/
theorem exists_splitColoring_of_splitCertificateOK
    (n ncolors : Nat) (blocks colors : List Nat)
    (h : SplitCert.splitCertificateOK n ncolors blocks colors = true) :
    ∃ c : Finset (Fin n) → Nat,
      (∀ A ∈ completionFamily n blocks, c A < ncolors) ∧
      (∀ A ∈ completionFamily n blocks, SplitFin A (c A)) ∧
      (∀ A ∈ completionFamily n blocks, ∀ B ∈ completionFamily n blocks,
        A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) := by
  classical
  let lines := completionLines n blocks
  simp only [SplitCert.splitCertificateOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hpren, hsplitall⟩ := h
  obtain ⟨hprelarge, hproper⟩ := hpren
  obtain ⟨hprepalette, _hlarge⟩ := hprelarge
  obtain ⟨hprebound, hpaletteall⟩ := hprepalette
  obtain ⟨hprelen, hboundall⟩ := hprebound
  obtain ⟨hlen, _hnodup⟩ := hprelen
  refine ⟨certColor lines colors, ?_, ?_, ?_⟩
  · intro A hA
    rw [completionFamily] at hA
    rcases Finset.mem_image.mp hA with ⟨m, hmfin, rfl⟩
    have hm : m ∈ lines := List.mem_toFinset.mp hmfin
    have hb : m < 2 ^ n := hboundall m hm
    have henc : encode (decode n m) = m := encode_decode hb
    rw [certColor_eq_of_mem hlen hm henc]
    exact hpaletteall _ (List.getElem_mem _)
  · intro A hA
    rw [completionFamily] at hA
    rcases Finset.mem_image.mp hA with ⟨m, hmfin, rfl⟩
    have hm : m ∈ lines := List.mem_toFinset.mp hmfin
    have hb : m < 2 ^ n := hboundall m hm
    have henc : encode (decode n m) = m := encode_decode hb
    have hpair := zip_pair_mem hlen hm
    have hsm := splitMask_spec (hsplitall _ hpair)
    have hc := certColor_eq_of_mem hlen hm henc
    rw [hc]
    rcases hsm with low | high
    · left
      intro i hi
      have hmempos : i.val + 1 ∈ positions1 n m := by
        rw [← henc]
        exact (mem_positions1_encode (decode n m) (i.val + 1)).mpr ⟨i, hi, rfl⟩
      exact low (i.val + 1) hmempos
    · right
      intro i hi
      have hmempos : i.val + 1 ∈ positions1 n m := by
        rw [← henc]
        exact (mem_positions1_encode (decode n m) (i.val + 1)).mpr ⟨i, hi, rfl⟩
      exact high (i.val + 1) hmempos
  · intro A hA B hB hne hmeet
    rw [completionFamily] at hA hB
    rcases Finset.mem_image.mp hA with ⟨ma, hmafin, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨mb, hmbfin, rfl⟩
    have hma : ma ∈ lines := List.mem_toFinset.mp hmafin
    have hmb : mb ∈ lines := List.mem_toFinset.mp hmbfin
    have hba : ma < 2 ^ n := hboundall ma hma
    have hbb : mb < 2 ^ n := hboundall mb hmb
    have henca : encode (decode n ma) = ma := encode_decode hba
    have hencb : encode (decode n mb) = mb := encode_decode hbb
    have hpaira := zip_pair_mem hlen hma
    have hpairb := zip_pair_mem hlen hmb
    have hmne : ma ≠ mb := by
      intro hmm
      exact hne (congrArg (decode n) hmm)
    have hinterbits0 : (encode (decode n ma) &&& encode (decode n mb)) ≠ 0 :=
      (inter_nonzero_iff (decode n ma) (decode n mb)).mpr hmeet
    have hinterbits : (ma &&& mb) ≠ 0 := by
      rwa [henca, hencb] at hinterbits0
    have hcne := properColoring_spec hproper _ hpaira _ hpairb hmne hinterbits
    intro hceq
    have hca := certColor_eq_of_mem hlen hma henca
    have hcb := certColor_eq_of_mem hlen hmb hencb
    rw [hca, hcb] at hceq
    exact hcne hceq

#print axioms exists_splitColoring_of_splitCertificateOK

end SplitCertSoundness
