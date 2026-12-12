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

theorem snd_mem_of_mem_zip {xs ys : List Nat} {x : Nat × Nat}
    (h : x ∈ xs.zip ys) : x.2 ∈ ys := by
  rcases List.mem_iff_getElem.mp h with ⟨i, hi, rfl⟩
  rw [List.getElem_zip]
  exact List.getElem_mem _

theorem properColoring_spec {ncolors : Nat} {lines : List (Nat × Nat)}
    (h : properColoring ncolors lines = true)
    (hpal : ∀ x ∈ lines, x.2 < ncolors) :
    ∀ x ∈ lines, ∀ y ∈ lines, x.1 ≠ y.1 → (x.1 &&& y.1) ≠ 0 → x.2 ≠ y.2 := by
  simp only [properColoring, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  intro x hx y hy hxy hinter hceq
  have hxg : x ∈ lines.filter fun mc => mc.2 = x.2 := by simp [hx]
  have hyg : y ∈ lines.filter fun mc => mc.2 = x.2 := by simp [hy, hceq]
  have hxydis := h x.2 (hpal x hx) x hxg y hyg
  exact hinter (hxydis.resolve_left hxy)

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


theorem list_getElem_congr_index {α : Type*} (l : List α) {i j : ℕ}
    (hij : i = j) (hi : i < l.length) (hj : j < l.length) :
    l[i]'hi = l[j]'hj := by
  subst j
  rfl

/-- `colorAtLine` agrees with the index-based canonical certificate color on every listed line. -/
theorem colorAtLine_eq_idxColor_of_mem {lines colors : List Nat}
    (hlen : colors.length = lines.length) {m : Nat} (hm : m ∈ lines) :
    colorAtLine lines colors m = some (colors[lines.idxOf m]'(by
      have hlt : lines.idxOf m < lines.length := List.idxOf_lt_length_iff.mpr hm
      omega)) := by
  induction lines generalizing colors with
  | nil => cases hm
  | cons x xs ih =>
    cases colors with
    | nil => simp at hlen
    | cons c cs =>
      simp only [colorAtLine, List.zip_cons_cons]
      by_cases hxm : x = m
      · subst x
        simp
      · have hmt : m ∈ xs := by
          have hmor := List.mem_cons.mp hm
          rcases hmor with h | h
          · exact False.elim (hxm h.symm)
          · exact h
        have hlen' : cs.length = xs.length := by simpa using hlen
        have hlt : xs.idxOf m < xs.length := List.idxOf_lt_length_iff.mpr hmt
        have hres := ih hlen' hmt
        rw [List.find?_cons]
        have hfalse : (fun mc => decide (mc.1 = m)) (x, c) = false := by
          simp [hxm]
        simp only [hfalse]
        change colorAtLine xs cs m = some ((c :: cs)[(x :: xs).idxOf m]'(by
          have hlt' : (x :: xs).idxOf m < (x :: xs).length := List.idxOf_lt_length_iff.mpr hm
          omega))
        rw [hres]
        have hidx : (x :: xs).idxOf m = xs.idxOf m + 1 := by
          rw [List.idxOf_cons]
          have hbeq : (x == m) = false := by simp [hxm]
          rw [hbeq]
          rfl
        have hltc : xs.idxOf m < cs.length := by
          rw [hlen']
          exact hlt
        apply congrArg some
        calc
          cs[xs.idxOf m]'hltc = (c :: cs)[xs.idxOf m + 1]'(by
              simp
              exact hltc) := by
            exact (List.getElem_cons_succ c cs (xs.idxOf m) (by
              simp
              exact hltc)).symm
          _ = (c :: cs)[(x :: xs).idxOf m]'(by
            have hlt' : (x :: xs).idxOf m < (x :: xs).length := List.idxOf_lt_length_iff.mpr hm
            omega) := by
            exact list_getElem_congr_index (c :: cs) hidx.symm _ _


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
    have hcne := properColoring_spec hproper (fun x hx => hpaletteall x.2 (snd_mem_of_mem_zip hx)) _ hpaira _ hpairb hmne hinterbits
    intro hceq
    have hca := certColor_eq_of_mem hlen hma henca
    have hcb := certColor_eq_of_mem hlen hmb hencb
    rw [hca, hcb] at hceq
    exact hcne hceq


/-- Explicit-certificate-color form of split-certificate soundness.  This refined interface is
needed when a distinguished-line side condition mentions the exact packed color index. -/
theorem certColor_spec_of_splitCertificateOK
    (n ncolors : Nat) (blocks colors : List Nat)
    (h : SplitCert.splitCertificateOK n ncolors blocks colors = true) :
    (∀ A ∈ completionFamily n blocks,
      certColor (completionLines n blocks) colors A < ncolors) ∧
    (∀ A ∈ completionFamily n blocks,
      SplitFin A (certColor (completionLines n blocks) colors A)) ∧
    (∀ A ∈ completionFamily n blocks, ∀ B ∈ completionFamily n blocks,
      A ≠ B → (A ∩ B).Nonempty →
      certColor (completionLines n blocks) colors A ≠
        certColor (completionLines n blocks) colors B) := by
  classical
  let lines := completionLines n blocks
  simp only [SplitCert.splitCertificateOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hpren, hsplitall⟩ := h
  obtain ⟨hprelarge, hproper⟩ := hpren
  obtain ⟨hprepalette, _hlarge⟩ := hprelarge
  obtain ⟨hprebound, hpaletteall⟩ := hprepalette
  obtain ⟨hprelen, hboundall⟩ := hprebound
  obtain ⟨hlen, _hnodup⟩ := hprelen
  change colors.length = lines.length at hlen
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rw [completionFamily] at hA
    rcases Finset.mem_image.mp hA with ⟨m, hmfin, rfl⟩
    have hm : m ∈ lines := List.mem_toFinset.mp hmfin
    have hb : m < 2 ^ n := hboundall m hm
    have henc : encode (decode n m) = m := encode_decode hb
    change certColor lines colors (decode n m) < ncolors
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
    have hc : certColor lines colors (decode n m) =
        colors[lines.idxOf m]'(by
          have hlt : lines.idxOf m < lines.length := List.idxOf_lt_length_iff.mpr hm
          omega) := certColor_eq_of_mem hlen hm henc
    change SplitFin (decode n m) (certColor lines colors (decode n m))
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
    have hcne := properColoring_spec hproper (fun x hx => hpaletteall x.2 (snd_mem_of_mem_zip hx)) _ hpaira _ hpairb hmne hinterbits
    intro hceq
    have hca : certColor lines colors (decode n ma) =
        colors[lines.idxOf ma]'(by
          have hlt : lines.idxOf ma < lines.length := List.idxOf_lt_length_iff.mpr hma
          omega) := certColor_eq_of_mem hlen hma henca
    have hcb : certColor lines colors (decode n mb) =
        colors[lines.idxOf mb]'(by
          have hlt : lines.idxOf mb < lines.length := List.idxOf_lt_length_iff.mpr hmb
          omega) := certColor_eq_of_mem hlen hmb hencb
    change certColor lines colors (decode n ma) = certColor lines colors (decode n mb) at hceq
    rw [hca, hcb] at hceq
    exact hcne hceq


#print axioms exists_splitColoring_of_splitCertificateOK

end SplitCertSoundness
