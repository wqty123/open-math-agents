import ExactFiveCertificateCompute
import ExactFivePairCertificateGlue
import SplitCertificateSoundness

/-!
# Semantic soundness for exact-five pair-certificate payloads

The first soundness interface keeps a small number of kernel-decidable bitwise side facts explicit:
bounds and bit counts.  These facts are validated row-by-row by `decide` in generated certificates.
The mathematical content is the transport from list-mask payload data to the semantic certificate
structure used in `ExactFivePairCertificateGlue`.
-/

namespace ExactFiveCertSoundness

open Finset
open scoped Classical
open E19Atomic E19AtomicMask
open SplitCert
open ExactFiveCert
open SplitCertSoundness
open ExactFivePairCertificateGlue

/-- Family represented by an exact-five payload: large blocks plus uncovered pair lines. -/
def exactFiveFamily (n : Nat) (blocks : List Nat) : Finset (Finset (Fin n)) :=
  ((blocks ++ pairLines n blocks).toFinset.image (decode n))

/-- Convert a natural color to a finite palette, defaulting by modulo on invalid data. -/
def colorFin (k x : Nat) (hk : 0 < k) : Fin k :=
  ⟨x % k, Nat.mod_lt x hk⟩

theorem colorFin_val_of_lt {k x : Nat} (hk : 0 < k) (hx : x < k) :
    (colorFin k x hk).val = x := by
  simp [colorFin, Nat.mod_eq_of_lt hx]

/-- Large color lookup in payload order. -/
def largeColorAt (blocks largeColors : List Nat) (A : Finset (Fin 13)) : Fin 5 :=
  colorFin 5 (certColor blocks largeColors A) (by decide)

/-- Pair color lookup in deterministic uncovered-pair order. -/
def pairColorAt (blocks pairColors : List Nat) (A : Finset (Fin 13)) : Fin 13 :=
  colorFin 13 (certColor (pairLines 13 blocks) pairColors A) (by decide)

theorem card_decode_of_lt {n mask : Nat} (h : mask < 2 ^ n) :
    (decode n mask).card = count mask := by
  have hc := count_encode (decode n mask)
  rw [encode_decode h] at hc
  exact hc.symm

theorem encode_eq_of_decode_of_lt {n mask : Nat} (h : mask < 2 ^ n) :
    encode (decode n mask) = mask :=
  encode_decode h

theorem encode_injective {n : Nat} : Function.Injective (encode : Finset (Fin n) → Nat) := by
  intro A B h
  have hdec := congrArg (decode n) h
  rw [decode_encode, decode_encode] at hdec
  exact hdec

theorem large_source_of_card_ge_three
    (blocks : List Nat)
    (hblockbound : ∀ b ∈ blocks, b < 2 ^ 13)
    (hpairbound : ∀ p ∈ pairLines 13 blocks, p < 2 ^ 13)
    (hcountpair : ∀ p ∈ pairLines 13 blocks, count p = 2)
    {A : Finset (Fin 13)}
    (hA : A ∈ exactFiveFamily 13 blocks) (hcard : 3 ≤ A.card) :
    encode A ∈ blocks := by
  rw [exactFiveFamily] at hA
  rcases Finset.mem_image.mp hA with ⟨m, hmfin, rfl⟩
  have hm : m ∈ blocks ++ pairLines 13 blocks := List.mem_toFinset.mp hmfin
  rcases List.mem_append.mp hm with hmb | hmp
  · have hb := hblockbound m hmb
    rw [encode_decode hb]
    exact hmb
  · exfalso
    have hb := hpairbound m hmp
    have hcard2 : (decode 13 m).card = 2 := by
      rw [card_decode_of_lt hb]
      exact hcountpair m hmp
    omega

theorem pair_source_of_card_eq_two
    (blocks : List Nat)
    (hblockbound : ∀ b ∈ blocks, b < 2 ^ 13)
    (hpairbound : ∀ p ∈ pairLines 13 blocks, p < 2 ^ 13)
    (hcountlarge : ∀ b ∈ blocks, 3 ≤ count b)
    {A : Finset (Fin 13)}
    (hA : A ∈ exactFiveFamily 13 blocks) (hcard : A.card = 2) :
    encode A ∈ pairLines 13 blocks := by
  rw [exactFiveFamily] at hA
  rcases Finset.mem_image.mp hA with ⟨m, hmfin, rfl⟩
  have hm : m ∈ blocks ++ pairLines 13 blocks := List.mem_toFinset.mp hmfin
  rcases List.mem_append.mp hm with hmb | hmp
  · exfalso
    have hb := hblockbound m hmb
    have hcardge : 3 ≤ (decode 13 m).card := by
      rw [card_decode_of_lt hb]
      exact hcountlarge m hmb
    omega
  · have hb := hpairbound m hmp
    rw [encode_decode hb]
    exact hmp

theorem properColoredMasks_spec {lines : List (Nat × Nat)}
    (h : properColoredMasks lines = true) :
    ∀ x ∈ lines, ∀ y ∈ lines, x.1 ≠ y.1 → (x.1 &&& y.1) ≠ 0 → x.2 ≠ y.2 := by
  simp only [properColoredMasks, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  intro x hx y hy hxy hinter
  exact ((h x hx y hy).resolve_right hinter).resolve_left hxy

theorem mixedAvoidance_spec {blocks largeColors : List Nat} {pairs : List (Nat × Nat)}
    (h : mixedAvoidance blocks largeColors pairs = true) :
    ∀ pc ∈ pairs, ∀ bc ∈ blocks.zip largeColors,
      (pc.1 &&& bc.1) ≠ 0 → pc.2 ≠ bc.2 := by
  simp only [mixedAvoidance, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  intro pc hpc bc hbc hinter
  exact (h pc hpc bc hbc).resolve_left hinter

/-- Build the semantic exact-five certificate from a computational payload.  The count/bound
side hypotheses are finite and are intended to be discharged by `decide` in generated rows. -/
def certificateOfPayload
    (blocks largeColors pairColors : List Nat)
    (hlenlarge : largeColors.length = blocks.length)
    (hlenpair : pairColors.length = (pairLines 13 blocks).length)
    (hlargepalette : ∀ c ∈ largeColors, c < 5)
    (hpairpalette : ∀ c ∈ pairColors, c < 13)
    (hproperlarge : properColoredMasks (blocks.zip largeColors) = true)
    (hproperpair : properColoredMasks ((pairLines 13 blocks).zip pairColors) = true)
    (hmixed : mixedAvoidance blocks largeColors ((pairLines 13 blocks).zip pairColors) = true)
    (hblockbound : ∀ b ∈ blocks, b < 2 ^ 13)
    (hpairbound : ∀ p ∈ pairLines 13 blocks, p < 2 ^ 13)
    (hcountlarge : ∀ b ∈ blocks, 3 ≤ count b)
    (hcountpair : ∀ p ∈ pairLines 13 blocks, count p = 2) :
    ExactFivePairCertificate (exactFiveFamily 13 blocks) := by
  classical
  refine ⟨largeColorAt blocks largeColors, pairColorAt blocks pairColors, ?_, ?_, ?_⟩
  · intro a ha b hb ha3 hb3 hne hmeet
    have hma : encode a ∈ blocks :=
      large_source_of_card_ge_three blocks hblockbound hpairbound hcountpair ha ha3
    have hmb : encode b ∈ blocks :=
      large_source_of_card_ge_three blocks hblockbound hpairbound hcountpair hb hb3
    have hpa := zip_pair_mem hlenlarge hma
    have hpb := zip_pair_mem hlenlarge hmb
    have hmne : encode a ≠ encode b := by
      intro h
      exact hne (encode_injective h)
    have hinter : (encode a &&& encode b) ≠ 0 :=
      (inter_nonzero_iff a b).mpr hmeet
    have hcne := properColoredMasks_spec hproperlarge _ hpa _ hpb hmne hinter
    intro hceq
    apply hcne
    have hca := certColor_eq_of_mem hlenlarge hma rfl
    have hcb := certColor_eq_of_mem hlenlarge hmb rfl
    have hca5 : (largeColorAt blocks largeColors a).val = certColor blocks largeColors a := by
      apply colorFin_val_of_lt
      rw [hca]
      exact hlargepalette _ (List.getElem_mem _)
    have hcb5 : (largeColorAt blocks largeColors b).val = certColor blocks largeColors b := by
      apply colorFin_val_of_lt
      rw [hcb]
      exact hlargepalette _ (List.getElem_mem _)
    have hval : certColor blocks largeColors a = certColor blocks largeColors b := by
      have hv := congrArg Fin.val hceq
      rwa [hca5, hcb5] at hv
    rw [← hca, ← hcb]
    exact hval
  · intro a ha b hb ha2 hb2 hne hmeet
    have hma : encode a ∈ pairLines 13 blocks :=
      pair_source_of_card_eq_two blocks hblockbound hpairbound hcountlarge ha ha2
    have hmb : encode b ∈ pairLines 13 blocks :=
      pair_source_of_card_eq_two blocks hblockbound hpairbound hcountlarge hb hb2
    have hpa := zip_pair_mem hlenpair hma
    have hpb := zip_pair_mem hlenpair hmb
    have hmne : encode a ≠ encode b := by
      intro h
      exact hne (encode_injective h)
    have hinter : (encode a &&& encode b) ≠ 0 :=
      (inter_nonzero_iff a b).mpr hmeet
    have hcne := properColoredMasks_spec hproperpair _ hpa _ hpb hmne hinter
    intro hceq
    apply hcne
    have hca := certColor_eq_of_mem hlenpair hma rfl
    have hcb := certColor_eq_of_mem hlenpair hmb rfl
    have hca13 : (pairColorAt blocks pairColors a).val = certColor (pairLines 13 blocks) pairColors a := by
      apply colorFin_val_of_lt
      rw [hca]
      exact hpairpalette _ (List.getElem_mem _)
    have hcb13 : (pairColorAt blocks pairColors b).val = certColor (pairLines 13 blocks) pairColors b := by
      apply colorFin_val_of_lt
      rw [hcb]
      exact hpairpalette _ (List.getElem_mem _)
    have hval : certColor (pairLines 13 blocks) pairColors a =
        certColor (pairLines 13 blocks) pairColors b := by
      have hv := congrArg Fin.val hceq
      rwa [hca13, hcb13] at hv
    rw [← hca, ← hcb]
    exact hval
  · intro p hp hp2 x hxp B hB hB3 hxB
    have hmp : encode p ∈ pairLines 13 blocks :=
      pair_source_of_card_eq_two blocks hblockbound hpairbound hcountlarge hp hp2
    have hmB : encode B ∈ blocks :=
      large_source_of_card_ge_three blocks hblockbound hpairbound hcountpair hB hB3
    have hpp := zip_pair_mem hlenpair hmp
    have hpb := zip_pair_mem hlenlarge hmB
    have hinter : (encode p &&& encode B) ≠ 0 :=
      (inter_nonzero_iff p B).mpr ⟨x, Finset.mem_inter.mpr ⟨hxp, hxB⟩⟩
    have hcne := mixedAvoidance_spec hmixed _ hpp _ hpb hinter
    intro hceq
    apply hcne
    have hcp := certColor_eq_of_mem hlenpair hmp rfl
    have hcB := certColor_eq_of_mem hlenlarge hmB rfl
    have hp13 : (pairColorAt blocks pairColors p).val =
        certColor (pairLines 13 blocks) pairColors p := by
      apply colorFin_val_of_lt
      rw [hcp]
      exact hpairpalette _ (List.getElem_mem _)
    have hB5 : (largeColorAt blocks largeColors B).val = certColor blocks largeColors B := by
      apply colorFin_val_of_lt
      rw [hcB]
      exact hlargepalette _ (List.getElem_mem _)
    have hv := congrArg Fin.val hceq
    simp [embed5] at hv
    rw [hp13] at hv
    rw [hB5] at hv
    rw [← hcp, ← hcB]
    exact hv


/-- Additional kernel-decidable bitwise facts needed for semantic transport. -/
def exactFiveSideOK (blocks : List Nat) : Bool :=
  (blocks.all fun b => decide (b < 2 ^ 13)) &&
  (blocks.all fun b => decide (3 ≤ count b)) &&
  ((pairLines 13 blocks).all fun p => decide (p < 2 ^ 13)) &&
  ((pairLines 13 blocks).all fun p => decide (count p = 2))

/-- Combined payload checker used for semantic soundness. -/
def exactFiveKernelCertificateOK (blocks largeColors pairColors : List Nat) : Bool :=
  exactFiveCertificateOK 13 blocks largeColors pairColors && exactFiveSideOK blocks

/-- Soundness directly from the combined computational checker. -/
theorem certificateOfKernelPayload
    (blocks largeColors pairColors : List Nat)
    (h : exactFiveKernelCertificateOK blocks largeColors pairColors = true) :
    Nonempty (ExactFivePairCertificate (exactFiveFamily 13 blocks)) := by
  rw [exactFiveKernelCertificateOK, Bool.and_eq_true] at h
  obtain ⟨hmain, hside⟩ := h
  simp only [exactFiveCertificateOK, Bool.and_eq_true, decide_eq_true_eq] at hmain
  obtain ⟨hmain7, hmixed⟩ := hmain
  obtain ⟨hmain6, hproperpair⟩ := hmain7
  obtain ⟨hmain5, hproperlarge⟩ := hmain6
  obtain ⟨hmain4, _hlargeOK⟩ := hmain5
  obtain ⟨hmain3, hpairpalB⟩ := hmain4
  obtain ⟨hmain2, hlargepalB⟩ := hmain3
  obtain ⟨hlenlarge, hlenpair⟩ := hmain2
  simp only [exactFiveSideOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hside
  obtain ⟨hside3, hcountpair⟩ := hside
  obtain ⟨hside2, hpairbound⟩ := hside3
  obtain ⟨hblockbound, hcountlarge⟩ := hside2
  have hlargepalette : ∀ c ∈ largeColors, c < 5 := by
    intro c hc
    exact of_decide_eq_true ((List.all_eq_true.mp hlargepalB) c hc)
  have hpairpalette : ∀ c ∈ pairColors, c < 13 := by
    intro c hc
    exact of_decide_eq_true ((List.all_eq_true.mp hpairpalB) c hc)
  exact ⟨certificateOfPayload blocks largeColors pairColors hlenlarge hlenpair
    hlargepalette hpairpalette hproperlarge hproperpair hmixed
    hblockbound hpairbound hcountlarge hcountpair⟩


/-- Existential certificate form used directly by the r2 endpoint architecture. -/
theorem exists_certificateOfKernelPayload
    (blocks largeColors pairColors : List Nat)
    (h : exactFiveKernelCertificateOK blocks largeColors pairColors = true) :
    ∃ _cert : ExactFivePairCertificate (exactFiveFamily 13 blocks), True := by
  obtain ⟨cert⟩ := certificateOfKernelPayload blocks largeColors pairColors h
  exact ⟨cert, trivial⟩


/-- Direct coloring conclusion when a target finset family is exactly the payload completion family. -/
theorem exists_subtype_coloring_of_kernelPayload_of_family_eq
    (L : Finset (Finset (Fin 13))) (blocks largeColors pairColors : List Nat)
    (hL : L = exactFiveFamily 13 blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (h : exactFiveKernelCertificateOK blocks largeColors pairColors = true) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  subst L
  obtain ⟨cert⟩ := certificateOfKernelPayload blocks largeColors pairColors h
  exact exists_subtype_certificateColor (exactFiveFamily 13 blocks) hsize cert

/-- Packed form of the combined exact-five kernel checker.  Large colors are unpacked from
3-bit fields and pair colors from 4-bit fields in exactly the deterministic order used by the
unpacked checker. -/
def exactFivePackedKernelCertificateOK
    (blocks : List Nat) (packedLarge packedPair : Nat) : Bool :=
  exactFivePackedCertificateOK 13 blocks packedLarge packedPair && exactFiveSideOK blocks

theorem certificateOfPackedKernelPayload
    (blocks : List Nat) (packedLarge packedPair : Nat)
    (h : exactFivePackedKernelCertificateOK blocks packedLarge packedPair = true) :
    Nonempty (ExactFivePairCertificate (exactFiveFamily 13 blocks)) := by
  have h2 : exactFiveKernelCertificateOK blocks
      (ExactFiveCert.unpackFixed 3 blocks.length packedLarge)
      (ExactFiveCert.unpackFixed 4 (pairLines 13 blocks).length packedPair) = true := by
    rw [exactFivePackedKernelCertificateOK, exactFivePackedCertificateOK] at h
    exact h
  exact certificateOfKernelPayload blocks
    (ExactFiveCert.unpackFixed 3 blocks.length packedLarge)
    (ExactFiveCert.unpackFixed 4 (pairLines 13 blocks).length packedPair) h2

theorem exists_subtype_coloring_of_packedKernelPayload_of_family_eq
    (L : Finset (Finset (Fin 13))) (blocks : List Nat) (packedLarge packedPair : Nat)
    (hL : L = exactFiveFamily 13 blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (h : exactFivePackedKernelCertificateOK blocks packedLarge packedPair = true) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have h2 : exactFiveKernelCertificateOK blocks
      (ExactFiveCert.unpackFixed 3 blocks.length packedLarge)
      (ExactFiveCert.unpackFixed 4 (pairLines 13 blocks).length packedPair) = true := by
    rw [exactFivePackedKernelCertificateOK, exactFivePackedCertificateOK] at h
    exact h
  exact exists_subtype_coloring_of_kernelPayload_of_family_eq L blocks
    (ExactFiveCert.unpackFixed 3 blocks.length packedLarge)
    (ExactFiveCert.unpackFixed 4 (pairLines 13 blocks).length packedPair) hL hsize h2

#print axioms certificateOfPackedKernelPayload
#print axioms exists_subtype_coloring_of_packedKernelPayload_of_family_eq

#print axioms certificateOfPayload
#print axioms certificateOfKernelPayload
#print axioms exists_certificateOfKernelPayload
#print axioms exists_subtype_coloring_of_kernelPayload_of_family_eq

end ExactFiveCertSoundness
