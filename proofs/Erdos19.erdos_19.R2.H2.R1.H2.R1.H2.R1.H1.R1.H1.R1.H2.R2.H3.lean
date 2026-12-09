import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
# Fisher/de Bruijn--Erdos clique bound for the Brooks large-clique residual

The proof below is the classical linear-algebra proof of the nonuniform Fisher
inequality.  For a pairwise-intersecting family in a linear hypergraph, the
incidence vectors are linearly independent: if a real linear combination
vanishes, dotting with each incidence vector gives equations from which all
coefficients must vanish.  Hence the family has at most as many edges as there
are vertices.  This makes the large-clique branch `R2.H3` vacuous; this file is the dense mechanical port.
-/

section

open Finset
open Matrix

def EflIncVec {n:ℕ} (A:Finset (Fin n)) : Fin n → ℝ := fun x => if x ∈ A then 1 else 0

lemma efl_incidence_dot {n:ℕ} (A B:Finset (Fin n)) :
    EflIncVec A ⬝ᵥ EflIncVec B = ((A ∩ B).card : ℝ) := by
  classical
  have hcard : ((A ∩ B).card : ℝ) = ∑ x : Fin n, (if x ∈ A ∩ B then (1:ℝ) else 0) := by
    rw [Finset.sum_boole]
    have hfilter : Finset.univ.filter (fun x => x ∈ A ∩ B) = A ∩ B := by
      ext x
      simp
    rw [hfilter]
  rw [dotProduct, hcard]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hA:x∈A <;> by_cases hB:x∈B <;> simp [EflIncVec,hA,hB]

lemma pairwise_linearIndependent {n:ℕ} (C:Finset (Finset (Fin n)))
    (hmin:∀ A ∈ C, 2 ≤ A.card)
    (hlin:∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card ≤ 1)
    (hpw:∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty) :
    LinearIndependent ℝ (fun A : {A // A ∈ C} => EflIncVec A.val) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum F hF
  have heq : ∀ F ∈ s, ((F.val.card : ℝ) - 1) * g F + ∑ i ∈ s, g i = 0 := by
    intro F hF
    have hdot : (∑ i ∈ s, g i • EflIncVec i.val) ⬝ᵥ EflIncVec F.val = 0 := by
      rw [hsum]
      simp
    rw [sum_dotProduct] at hdot
    simp_rw [smul_dotProduct] at hdot
    have hcard : ∑ i ∈ s, g i * (((i.val ∩ F.val).card : ℝ)) = 0 := by
      simpa [efl_incidence_dot, smul_eq_mul] using hdot
    have hinter (i : {A // A ∈ C}) (hiF : i ≠ F) :
        ((i.val ∩ F.val).card : ℝ) = 1 := by
      have hne : i.val ≠ F.val := Subtype.coe_injective.ne hiF
      have hp := hpw i.val i.property F.val F.property hne
      have hl := hlin i.val i.property F.val F.property hne
      have hpos : 0 < (i.val ∩ F.val).card := Finset.card_pos.mpr hp
      have hnat : (i.val ∩ F.val).card = 1 := by omega
      rw [hnat]
      norm_num
    have hdiag : ((F.val ∩ F.val).card : ℝ) = (F.val.card : ℝ) := by simp
    have hoff : ∑ i ∈ s.erase F, g i * (((i.val ∩ F.val).card : ℝ)) = ∑ i ∈ s.erase F, g i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiF : i ≠ F := (Finset.mem_erase.mp hi).1
      rw [hinter i hiF]
      ring
    have hsplit : ∑ i ∈ s, g i * (((i.val ∩ F.val).card : ℝ)) =
        ∑ i ∈ s.erase F, g i + g F * (F.val.card : ℝ) := by
      calc
        ∑ i ∈ s, g i * (((i.val ∩ F.val).card : ℝ))
            = ∑ i ∈ s.erase F, g i * (((i.val ∩ F.val).card : ℝ)) +
              g F * (((F.val ∩ F.val).card : ℝ)) := by
              exact (Finset.sum_erase_add s (fun i => g i * (((i.val ∩ F.val).card : ℝ))) hF).symm
        _ = ∑ i ∈ s.erase F, g i + g F * (F.val.card : ℝ) := by
              rw [hoff, hdiag]
    have hg : ∑ i ∈ s.erase F, g i + g F = ∑ i ∈ s, g i :=
      Finset.sum_erase_add s g hF
    have hs : ∑ i ∈ s.erase F, g i + g F * (F.val.card : ℝ) = 0 := by
      rw [← hsplit]
      exact hcard
    calc
      ((F.val.card : ℝ) - 1) * g F + ∑ i ∈ s, g i
          = ∑ i ∈ s.erase F, g i + g F * (F.val.card : ℝ) := by
            rw [← hg]
            ring
      _ = 0 := hs
  set S : ℝ := ∑ i ∈ s, g i
  have hmne (i : {A // A ∈ C}) : ((i.val.card : ℝ) - 1) ≠ 0 := by
    have hc := hmin i.val i.property
    have hcr : (2:ℝ) ≤ i.val.card := by exact_mod_cast hc
    linarith
  have hcoef (i : {A // A ∈ C}) (hi : i ∈ s) :
      g i = -S / ((i.val.card : ℝ) - 1) := by
    have hi_eq := heq i hi
    have hm := hmne i
    field_simp [hm]
    linarith
  have hSeq : S = -S * ∑ i ∈ s, (((i.val.card : ℝ) - 1)⁻¹) := by
    calc
      S = ∑ i ∈ s, g i := rfl
      _ = ∑ i ∈ s, -S / ((i.val.card : ℝ) - 1) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hcoef i hi
      _ = -S * ∑ i ∈ s, (((i.val.card : ℝ) - 1)⁻¹) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [div_eq_mul_inv]
  have hTpos : 0 < ∑ i ∈ s, (((i.val.card : ℝ) - 1)⁻¹) := by
    apply Finset.sum_pos
    · intro i hi
      have hc := hmin i.val i.property
      have hcr : (2:ℝ) ≤ i.val.card := by exact_mod_cast hc
      have hposd : 0 < (i.val.card : ℝ) - 1 := by linarith
      exact inv_pos.mpr hposd
    · exact ⟨F, hF⟩
  have hSzero : S = 0 := by
    have hprod : S * (1 + ∑ i ∈ s, (((i.val.card : ℝ) - 1)⁻¹)) = 0 := by
      linarith [hSeq]
    have hne : (1 + ∑ i ∈ s, (((i.val.card : ℝ) - 1)⁻¹)) ≠ 0 := by
      have hgt : 0 < 1 + ∑ i ∈ s, (((i.val.card : ℝ) - 1)⁻¹) := by linarith [hTpos]
      exact ne_of_gt hgt
    exact (mul_eq_zero.mp hprod).resolve_right hne
  have hmain : ((F.val.card : ℝ) - 1) * g F = 0 := by
    have he := heq F hF
    rw [hSzero] at he
    linarith
  exact (mul_eq_zero.mp hmain).resolve_left (hmne F)

theorem pairwise_intersecting_card_le {n:ℕ} (C:Finset (Finset (Fin n)))
    (hmin:∀ A ∈ C, 2 ≤ A.card)
    (hlin:∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card ≤ 1)
    (hpw:∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty) :
    C.card ≤ n := by
  classical
  have hli := pairwise_linearIndependent C hmin hlin hpw
  have hcard := hli.fintype_card_le_finrank (R := ℝ) (M := Fin n → ℝ)
  rw [Fintype.card_coe] at hcard
  simpa [Module.finrank_fintype_fun_eq_card] using hcard

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H3 := by
  intro n r K hdeg hcl hB hS hr hn_ge hpack witness hsize hlin
  obtain ⟨C, hCK, hpwC0, hCn⟩ := hcl
  have hminC : ∀ A ∈ C, 2 ≤ A.card := by
    intro A hA
    have hk := hsize A (hCK hA)
    omega
  have hlinC : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB hne
    exact hlin A (hCK hA) B (hCK hB) hne
  have hle := pairwise_intersecting_card_le C hminC hlinC hpwC0
  omega

end
