import HindmanFin13ImageTransport

/-!
# Star-pair transport for the Hindman support12 lane

If a vertex is absent from every large block, then every line through it has cardinality two.
After embedding that vertex as natural position `13`, every embedded line through `13` is therefore
exactly a Hindman star pair.
-/

namespace HindmanStarPairTransport

open Finset
open scoped Classical

theorem star_pairs_of_missing_large_vertex
    (L : Finset (Finset (Fin 13))) (e : Fin 13 ↪ ℕ) (v0 : Fin 13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlargeavoid : ∀ a ∈ L, 3 ≤ a.card → v0 ∉ a)
    (hnew : e v0 = 13)
    (hrange : ∀ v : Fin 13, v ≠ v0 → 1 ≤ e v ∧ e v ≤ 12) :
    ∀ A ∈ L.image (Finset.map e), 13 ∈ A →
      ∃ x : ℕ, 1 ≤ x ∧ x ≤ 12 ∧ A = {x, 13} := by
  classical
  intro A hA h13
  rcases Finset.mem_image.mp hA with ⟨B,hB,rfl⟩
  have hv0B : v0 ∈ B := by
    rw [Finset.mem_map] at h13
    rcases h13 with ⟨v,hv,hve⟩
    have hvv0 : v = v0 := e.injective (by rw [hve,hnew])
    simpa [hvv0] using hv
  have hcardle : B.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ B.card := by omega
    exact hlargeavoid B hB h3 hv0B
  have hcard2 : B.card = 2 := by
    have hge := hsize B hB
    omega
  rcases Finset.card_eq_two.mp hcard2 with ⟨a,b,hab,rB⟩
  have hv0ab : v0 = a ∨ v0 = b := by
    have : v0 ∈ ({a,b} : Finset (Fin 13)) := by simpa [← rB] using hv0B
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  rcases hv0ab with rfl | rfl
  · refine ⟨e b, (hrange b hab.symm).1, (hrange b hab.symm).2, ?_⟩
    rw [rB]
    ext y
    simp [hnew, or_comm]
  · refine ⟨e a, (hrange a hab).1, (hrange a hab).2, ?_⟩
    rw [rB]
    ext y
    simp [hnew, or_comm]

#print axioms star_pairs_of_missing_large_vertex

/-- Positive-natural embedding induced by a permutation of the thirteen finite vertices. -/
def embeddingOfEquiv (σ : Fin 13 ≃ Fin 13) : Fin 13 ↪ ℕ where
  toFun v := σ v + 1
  inj' := by
    intro a b h
    have hv : (σ a).val = (σ b).val := Nat.succ.inj h
    exact σ.injective (Fin.ext hv)

/-- Range of `embeddingOfEquiv` away from the vertex mapped to finite position twelve. -/
theorem embeddingOfEquiv_range_of_ne
    (σ : Fin 13 ≃ Fin 13) (v0 v : Fin 13)
    (hnew : σ v0 = 12) (hv : v ≠ v0) :
    1 ≤ embeddingOfEquiv σ v ∧ embeddingOfEquiv σ v ≤ 12 := by
  have hpos : 1 ≤ embeddingOfEquiv σ v := by
    change 1 ≤ (σ v).val + 1
    omega
  have hlt : (σ v).val < 13 := (σ v).isLt
  have hne12 : σ v ≠ 12 := by
    intro h12
    apply hv
    apply σ.injective
    rw [h12, hnew]
  have hneval : (σ v).val ≠ 12 := by
    intro hv
    exact hne12 (Fin.ext hv)
  have hle : embeddingOfEquiv σ v ≤ 12 := by
    change (σ v).val + 1 ≤ 12
    omega
  exact ⟨hpos,hle⟩

/-- Canonical star-pair color: the unique outside point minus one. -/
noncomputable def canonicalStarColor (A : Finset ℕ) : ℕ :=
  if h : (A.erase 13).Nonempty then (A.erase 13).min' h - 1 else 0

theorem canonicalStarColor_pair {x : ℕ} (hx1 : 1 ≤ x) (hx12 : x ≤ 12) :
    canonicalStarColor ({x,13} : Finset ℕ) = x - 1 := by
  classical
  unfold canonicalStarColor
  have hxne : x ≠ 13 := by omega
  have herase : ({x,13} : Finset ℕ).erase 13 = {x} := by
    ext y
    by_cases hyx : y = x
    · subst y
      simp [hxne]
    · by_cases hy13 : y = 13
      · subst y
        simp [hyx]
      · simp [hyx, hy13]
  rw [herase]
  simp

/-- Combined one-row transport theorem.  Apart from the residual completion-family equality, all
star-pair hypotheses are derived from the missing large-support vertex. -/
theorem exists_fin13SubtypeColoring_of_certificate_of_missing_large_vertex
    (L : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlargeavoid : ∀ a ∈ L, 3 ≤ a.card → v0 ∉ a)
    (hnew : σ v0 = 12)
    (blocks colors : List Nat)
    (hcert : SplitCert.splitCertificateOK 12 12 blocks colors = true)
    (hres : (L.image (Finset.map (embeddingOfEquiv σ))).filter (fun A => 13 ∉ A) =
      SplitCertificateNatTransport.natCompletionFamily blocks) :
    ∃ d : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  let e := embeddingOfEquiv σ
  have henew : e v0 = 13 := by
    change (σ v0).val + 1 = 13
    have hv0val : (σ v0).val = 12 := congrArg Fin.val hnew
    omega
  have herange : ∀ v : Fin 13, v ≠ v0 → 1 ≤ e v ∧ e v ≤ 12 := by
    intro v hv
    exact embeddingOfEquiv_range_of_ne σ v0 v hnew hv
  exact HindmanFin13ImageTransport.exists_fin13SubtypeColoring_of_natImageCertificate
    L e blocks colors canonicalStarColor hcert hres
    (star_pairs_of_missing_large_vertex L e v0 hsize hlargeavoid henew herange)
    (fun x hx1 hx12 => canonicalStarColor_pair hx1 hx12)

#print axioms exists_fin13SubtypeColoring_of_certificate_of_missing_large_vertex

end HindmanStarPairTransport
