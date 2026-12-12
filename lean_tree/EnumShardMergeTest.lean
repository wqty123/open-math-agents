import Mathlib
open Finset

namespace EnumShardMergeTest

def V (F : Finset (Finset (Fin 13))) : Prop :=
  (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
  (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23

def D (support : Nat) (F : Finset (Finset (Fin 13))) : Prop :=
  6 ≤ F.card ∧ F.card ≤ 11 ∧ (F.biUnion id).card = support

def Coloring (F : Finset (Finset (Fin 13))) : Prop :=
  ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
    A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
    B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

def Shard (key : Finset (Finset (Fin 13)) → Nat) (support lo hi : Nat) : Prop :=
  ∃ T : Finset (Finset (Finset (Fin 13))),
    (∀ F ∈ T, V F ∧ D support F) ∧
    (∀ F ∈ T, Coloring F) ∧
    (∀ G : Finset (Finset (Fin 13)), V G → D support G →
      lo ≤ key G ∧ key G < hi →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))

theorem merge2 (key : Finset (Finset (Fin 13)) → Nat) (support lo mid hi : Nat) :
    Shard key support lo mid → Shard key support mid hi → Shard key support lo hi := by
  rintro ⟨T1,hv1,hc1,hcover1⟩ ⟨T2,hv2,hc2,hcover2⟩
  refine ⟨T1 ∪ T2, ?_, ?_, ?_⟩
  · intro F hF
    rw [Finset.mem_union] at hF
    rcases hF with hF|hF
    · exact hv1 F hF
    · exact hv2 F hF
  · intro F hF
    rw [Finset.mem_union] at hF
    rcases hF with hF|hF
    · exact hc1 F hF
    · exact hc2 F hF
  · intro G hv hd hk
    by_cases hmid : key G < mid
    · rcases hcover1 G hv hd ⟨hk.1, hmid⟩ with ⟨F,hF,e,hG⟩
      exact ⟨F, Finset.mem_union_left _ hF, e, hG⟩
    · have hm : mid ≤ key G := by omega
      rcases hcover2 G hv hd ⟨hm, hk.2⟩ with ⟨F,hF,e,hG⟩
      exact ⟨F, Finset.mem_union_right _ hF, e, hG⟩

theorem merge3 (key : Finset (Finset (Fin 13)) → Nat) (support x0 x1 x2 x3 : Nat) :
    Shard key support x0 x1 → Shard key support x1 x2 → Shard key support x2 x3 →
      Shard key support x0 x3 := by
  intro h1 h2 h3
  exact merge2 key support x0 x2 x3 (merge2 key support x0 x1 x2 h1 h2) h3

theorem merge4 (key : Finset (Finset (Fin 13)) → Nat) (support x0 x1 x2 x3 x4 : Nat) :
    Shard key support x0 x1 → Shard key support x1 x2 →
    Shard key support x2 x3 → Shard key support x3 x4 →
      Shard key support x0 x4 := by
  intro h1 h2 h3 h4
  exact merge2 key support x0 x2 x4 (merge2 key support x0 x1 x2 h1 h2)
    (merge2 key support x2 x3 x4 h3 h4)

/-- Exact shape of the upstream finite-enumeration H1 endpoint, restricted to support 12. -/
def ParentH1 : Prop := ∃ T : Finset (Finset (Finset (Fin 13))),
  (∀ F ∈ T, (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
    6 ≤ F.card ∧ F.card ≤ 11 ∧ (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 ∧
    (F.biUnion id).card = 12) ∧
  (∀ F ∈ T, Coloring F) ∧
  ∀ G : Finset (Finset (Fin 13)),
    (∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5) →
    (∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card ≤ 1) →
    6 ≤ G.card → G.card ≤ 11 → (∑ a ∈ G, (a.card.choose 2 - 1)) ≤ 23 →
    (G.biUnion id).card = 12 →
    ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding)

theorem rootShard_implies_parentH1
    (key : Finset (Finset (Fin 13)) → Nat) (rootBound : Nat)
    (hbound : ∀ G : Finset (Finset (Fin 13)), V G → D 12 G → key G < rootBound) :
    Shard key 12 0 rootBound → ParentH1 := by
  rintro ⟨T,hvT,hcT,hcover⟩
  refine ⟨T, ?_, hcT, ?_⟩
  · intro F hF
    rcases hvT F hF with ⟨hv,hd⟩
    exact ⟨hv.1, hv.2.1, hd.1, hd.2.1, hv.2.2, hd.2.2⟩
  · intro G hgsz hglin hg6 hg11 hgcost hgsupp
    have hv : V G := ⟨hgsz, hglin, hgcost⟩
    have hd : D 12 G := ⟨hg6, hg11, hgsupp⟩
    exact hcover G hv hd ⟨Nat.zero_le _, hbound G hv hd⟩

#print axioms rootShard_implies_parentH1

#print axioms merge2
#print axioms merge4

end EnumShardMergeTest
