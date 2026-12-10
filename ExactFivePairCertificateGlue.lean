import Mathlib.Tactic

/-!
# Exact-five large coloring plus pair-edge certificate glue

This file isolates the semantic glue used by the exact-five r2 high-pair lane.  A certificate
consists of a proper five-coloring of the large blocks and a proper thirteen-coloring of the pair
blocks which avoids, at every endpoint, the colors of incident large blocks.  The two colorings then
combine into a proper coloring of the whole linear family.
-/

namespace ExactFivePairCertificateGlue

open scoped Classical

/-- Embed a five-color large-block palette in the thirteen-color full palette. -/
def embed5 (c : Fin 5) : Fin 13 :=
  ⟨c.1, Nat.lt_trans c.2 (by decide)⟩

theorem embed5_injective : Function.Injective embed5 := by
  intro a b h
  have hv : (embed5 a).val = (embed5 b).val := congrArg Fin.val h
  exact Fin.ext hv

/-- Certificate data for the exact-five constructive lane. -/
structure ExactFivePairCertificate (L : Finset (Finset (Fin 13))) where
  clarge : Finset (Fin 13) → Fin 5
  cpair : Finset (Fin 13) → Fin 13
  hlargeproper : ∀ a ∈ L, ∀ b ∈ L, 3 ≤ a.card → 3 ≤ b.card →
    a ≠ b → (a ∩ b).Nonempty → clarge a ≠ clarge b
  hpairproper : ∀ a ∈ L, ∀ b ∈ L, a.card = 2 → b.card = 2 →
    a ≠ b → (a ∩ b).Nonempty → cpair a ≠ cpair b
  hmixed : ∀ p ∈ L, p.card = 2 → ∀ x ∈ p, ∀ B ∈ L, 3 ≤ B.card → x ∈ B →
    cpair p ≠ embed5 (clarge B)

/-- The full coloring induced by an exact-five pair certificate. -/
def certificateColor {L : Finset (Finset (Fin 13))}
    (cert : ExactFivePairCertificate L) : Finset (Fin 13) → Fin 13 :=
  fun A => if 3 ≤ A.card then embed5 (cert.clarge A) else cert.cpair A

/-- Fixed large five-coloring plus endpoint-avoiding pair coloring gives a proper full coloring. -/
theorem proper_certificateColor
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (cert : ExactFivePairCertificate L) :
    ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty →
      certificateColor cert a ≠ certificateColor cert b := by
  classical
  intro a ha b hb hne hmeet
  change (if 3 ≤ a.card then embed5 (cert.clarge a) else cert.cpair a) ≠
    (if 3 ≤ b.card then embed5 (cert.clarge b) else cert.cpair b)
  by_cases ha3 : 3 ≤ a.card
  · by_cases hb3 : 3 ≤ b.card
    · rw [if_pos ha3, if_pos hb3]
      intro heq
      exact cert.hlargeproper a ha b hb ha3 hb3 hne hmeet (embed5_injective heq)
    · rw [if_pos ha3, if_neg hb3]
      have hb2 : b.card = 2 := by
        have h2 := hsize b hb
        omega
      obtain ⟨x, hx⟩ := hmeet
      have hxa : x ∈ a := (Finset.mem_inter.mp hx).1
      have hxb : x ∈ b := (Finset.mem_inter.mp hx).2
      intro heq
      exact cert.hmixed b hb hb2 x hxb a ha ha3 hxa heq.symm
  · have ha2 : a.card = 2 := by
      have h2 := hsize a ha
      omega
    by_cases hb3 : 3 ≤ b.card
    · rw [if_neg ha3, if_pos hb3]
      obtain ⟨x, hx⟩ := hmeet
      have hxa : x ∈ a := (Finset.mem_inter.mp hx).1
      have hxb : x ∈ b := (Finset.mem_inter.mp hx).2
      intro heq
      exact cert.hmixed a ha ha2 x hxa b hb hb3 hxb heq
    · have hb2 : b.card = 2 := by
        have h2 := hsize b hb
        omega
      rw [if_neg ha3, if_neg hb3]
      exact cert.hpairproper a ha b hb ha2 hb2 hne hmeet

/-- Packaged existential conclusion used by the finite high-pair endpoint. -/
theorem exists_certificateColor
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (cert : ExactFivePairCertificate L) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b :=
  ⟨certificateColor cert, proper_certificateColor L hsize cert⟩

/-- Subtype-valued conclusion matching the finite high-pair endpoint interfaces. -/
theorem exists_subtype_certificateColor
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (cert : ExactFivePairCertificate L) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  refine ⟨fun A => certificateColor cert A.val, ?_⟩
  intro A B hne hmeet
  have hneval : A.val ≠ B.val := by
    intro h
    exact hne (Subtype.ext h)
  exact proper_certificateColor L hsize cert A.val A.2 B.val B.2 hneval hmeet

#print axioms proper_certificateColor
#print axioms exists_certificateColor
#print axioms exists_subtype_certificateColor

end ExactFivePairCertificateGlue
