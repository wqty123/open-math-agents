import Mathlib

/-!
Generic semantic completeness theorem for anchored saturation certificates.

The certificate checker only has to establish a one-step saturation property.  This file proves
the induction layer: every valid unordered extension is represented by a stored node up to a core
automorphism.  The action type is abstract, so the same theorem applies to vertex permutations
acting on extension blocks.
-/

namespace E19AnchoredSaturationSemantics

open Finset

variable {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]

/-- Action of a core automorphism on an unordered extension configuration. -/
def smulFinset (g : G) (Y : Finset α) : Finset α :=
  Y.image fun x => g • x

theorem smulFinset_one (Y : Finset α) : smulFinset (1 : G) Y = Y := by
  ext x
  simp [smulFinset]

theorem smulFinset_insert (g : G) (x : α) (Y : Finset α) :
    smulFinset g (insert x Y) = insert (g • x) (smulFinset g Y) := by
  ext y
  simp [smulFinset]

theorem smulFinset_comp (k g : G) (Y : Finset α) :
    smulFinset k (smulFinset g Y) = smulFinset (k * g) Y := by
  ext x
  simp [smulFinset, mul_smul]

theorem mem_smulFinset_of_mem {g : G} {x : α} {Y : Finset α} (hx : x ∈ Y) :
    g • x ∈ smulFinset g Y := by
  rw [smulFinset, Finset.mem_image]
  exact ⟨x, hx, rfl⟩

theorem not_mem_smulFinset_of_not_mem {g : G} {x : α} {Y : Finset α}
    (hx : x ∉ Y) : g • x ∉ smulFinset g Y := by
  intro hin
  rw [smulFinset, Finset.mem_image] at hin
  obtain ⟨y, hy, hyx⟩ := hin
  have : y = x := MulAction.injective g hyx
  subst this
  exact hx hy

/-- One-step saturation property checked by the finite proofcert.  For every stored node and
every legal absent addition, either the child is stored directly or an automorphism image of it
is stored. -/
def OneStepSaturated
    (nodes : Finset (Finset α))
    (legal : Finset α → α → Prop)
    (isAuto : G → Prop) : Prop :=
  ∀ A ∈ nodes, ∀ x, legal A x → x ∉ A →
    insert x A ∈ nodes ∨ ∃ g, isAuto g ∧ smulFinset g (insert x A) ∈ nodes

/-- Representation of an arbitrary configuration by a stored node up to automorphism. -/
def Represented (nodes : Finset (Finset α)) (isAuto : G → Prop) (Y : Finset α) : Prop :=
  ∃ A ∈ nodes, ∃ g, isAuto g ∧ smulFinset g Y = A

/-- Saturation induction.  The hypotheses on `valid/legal` are the exact semantic obligations
that remain for the concrete geometric proofcert:
validity is hereditary under deletion, every element of a valid configuration is a legal addition
to the rest, and legality is invariant under core automorphisms. -/
theorem represented_of_oneStepSaturated
    (nodes : Finset (Finset α))
    (valid : Finset α → Prop)
    (legal : Finset α → α → Prop)
    (isAuto : G → Prop)
    (hempty : ∅ ∈ nodes)
    (hsat : OneStepSaturated nodes legal isAuto)
    (hauto_one : isAuto 1)
    (hauto_mul : ∀ k g, isAuto k → isAuto g → isAuto (k * g))
    (hvalid_erase : ∀ Y x, valid Y → x ∈ Y → valid (Y.erase x))
    (hlegal_of_valid : ∀ Y x, valid Y → x ∈ Y → legal (Y.erase x) x)
    (hlegal_smul : ∀ A x g, legal A x → isAuto g → legal (smulFinset g A) (g • x))
    (Y : Finset α) (hY : valid Y) :
    Represented nodes isAuto Y := by
  revert hY
  induction Y using Finset.induction_on with
  | empty =>
      intro _hY
      refine ⟨∅, hempty, 1, hauto_one, ?_⟩
      rw [smulFinset_one]
  | insert b s hb ih =>
      intro hvalid_insert
      have hbmem : b ∈ insert b s := Finset.mem_insert_self b s
      have herase_eq : (insert b s).erase b = s := Finset.erase_insert hb
      have hvalids : valid s := by
        have hv := hvalid_erase (insert b s) b hvalid_insert hbmem
        rwa [herase_eq] at hv
      have hlegals : legal s b := by
        have hl := hlegal_of_valid (insert b s) b hvalid_insert hbmem
        rwa [herase_eq] at hl
      obtain ⟨A, hA, g, hg, hrep⟩ := ih hvalids
      have hxlegal : legal A (g • b) := by
        have hl := hlegal_smul s b g hlegals hg
        rwa [hrep] at hl
      have hxnot : g • b ∉ A := by
        have hn := not_mem_smulFinset_of_not_mem (g := g) (x := b) (Y := s) hb
        rwa [hrep] at hn
      rcases hsat A hA (g • b) hxlegal hxnot with hdirect | ⟨k, hk, hchild⟩
      · refine ⟨insert (g • b) A, hdirect, g, hg, ?_⟩
        rw [smulFinset_insert, hrep]
      · refine ⟨smulFinset k (insert (g • b) A), hchild, k * g,
          hauto_mul k g hk hg, ?_⟩
        have hfirst : smulFinset g (insert b s) = insert (g • b) A := by
          rw [smulFinset_insert, hrep]
        rw [← hfirst]
        exact (smulFinset_comp k g (insert b s)).symm

#print axioms represented_of_oneStepSaturated

/-- Vertex permutations act on vertex blocks by image.  This is the concrete action used by the
anchored highclique saturation certificate. -/
instance instPermMulActionFinset13 : MulAction (Fin 13 ≃ Fin 13) (Finset (Fin 13)) where
  smul σ A := A.map σ.toEmbedding
  one_smul A := by
    change A.map (1 : Fin 13 ≃ Fin 13).toEmbedding = A
    rw [show (1 : Fin 13 ≃ Fin 13).toEmbedding = Function.Embedding.refl _ from rfl,
      Finset.map_refl]
  mul_smul σ τ A := by
    change A.map (σ * τ).toEmbedding = (A.map τ.toEmbedding).map σ.toEmbedding
    ext x
    simp
    change (σ * τ)⁻¹ x ∈ A ↔ τ⁻¹ (σ⁻¹ x) ∈ A
    rw [mul_inv_rev]
    rfl

/-- Concrete thirteen-point form of saturation completeness. -/
theorem represented_of_oneStepSaturated_fin13
    (nodes : Finset (Finset (Finset (Fin 13))))
    (valid : Finset (Finset (Fin 13)) → Prop)
    (legal : Finset (Finset (Fin 13)) → Finset (Fin 13) → Prop)
    (isAuto : (Fin 13 ≃ Fin 13) → Prop)
    (hempty : ∅ ∈ nodes)
    (hsat : OneStepSaturated nodes legal isAuto)
    (hauto_one : isAuto 1)
    (hauto_mul : ∀ k g, isAuto k → isAuto g → isAuto (k * g))
    (hvalid_erase : ∀ Y x, valid Y → x ∈ Y → valid (Y.erase x))
    (hlegal_of_valid : ∀ Y x, valid Y → x ∈ Y → legal (Y.erase x) x)
    (hlegal_smul : ∀ A x g, legal A x → isAuto g → legal (smulFinset g A) (g • x))
    (Y : Finset (Finset (Fin 13))) (hY : valid Y) :
    Represented nodes isAuto Y :=
  represented_of_oneStepSaturated nodes valid legal isAuto hempty hsat hauto_one hauto_mul
    hvalid_erase hlegal_of_valid hlegal_smul Y hY

#print axioms represented_of_oneStepSaturated_fin13

end E19AnchoredSaturationSemantics
