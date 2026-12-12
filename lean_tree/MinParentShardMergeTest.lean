import MinParentKeyInvarianceTest
import EnumShardMergeTest

open Finset
open ModPolyInvariantKey
open SizeInterMaximality
open EnumShardMergeTest

namespace MinParentShardMergeTest

abbrev Fam := Finset (Finset (Fin 13))

def CoverMin (support lo hi : Nat) (G : Fam) : Prop :=
  ∃ x, MaximalSI G x ∧
    (∀ y, MaximalSI G y → key3 (G.erase x) ≤ key3 (G.erase y)) ∧
    lo ≤ key3 (G.erase x) ∧ key3 (G.erase x) < hi

def Shard (support lo hi : Nat) : Prop :=
  ∃ T : Finset Fam,
    (∀ F ∈ T, V F ∧ D support F) ∧
    (∀ F ∈ T, Coloring F) ∧
    (∀ G : Fam, V G → D support G → CoverMin support lo hi G →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))

theorem merge2 (support lo mid hi : Nat) :
    Shard support lo mid → Shard support mid hi → Shard support lo hi := by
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
  · intro G hv hd ⟨x,hxmax,hxmin,hlo,hhi⟩
    by_cases hmid : key3 (G.erase x) < mid
    · rcases hcover1 G hv hd ⟨x,hxmax,hxmin,hlo,hmid⟩ with ⟨F,hF,e,hG⟩
      exact ⟨F, Finset.mem_union_left _ hF, e, hG⟩
    · have hm : mid ≤ key3 (G.erase x) := by omega
      rcases hcover2 G hv hd ⟨x,hxmax,hxmin,hm,hhi⟩ with ⟨F,hF,e,hG⟩
      exact ⟨F, Finset.mem_union_right _ hF, e, hG⟩

theorem rootShard_implies_parentH1 :
    Shard 12 0 (220 * modulus) → ParentH1 := by
  rintro ⟨T,hvT,hcT,hcover⟩
  refine ⟨T, ?_, hcT, ?_⟩
  · intro F hF
    rcases hvT F hF with ⟨hv,hd⟩
    exact ⟨hv.1, hv.2.1, hd.1, hd.2.1, hv.2.2, hd.2.2⟩
  · intro G hgsz hglin hg6 hg11 hgcost hgsupp
    have hv : V G := ⟨hgsz, hglin, hgcost⟩
    have hd : D 12 G := ⟨hg6, hg11, hgsupp⟩
    have hpos : 0 < G.card := by omega
    have hne : G.Nonempty := Finset.card_pos.mp hpos
    rcases MinParentKeyInvarianceTest.exists_minParentWitness key3 G hne with ⟨x,hxwit⟩
    have hsub : G.erase x ⊆ G := Finset.erase_subset x G
    have hcardle : (G.erase x).card ≤ G.card := Finset.card_le_card hsub
    have hcard11 : (G.erase x).card ≤ 11 := by omega
    have hb := key3_lt_rootBound_of_card_le (G.erase x) hcard11
    exact hcover G hv hd ⟨x,hxwit.1,hxwit.2,Nat.zero_le _,hb⟩

#print axioms rootShard_implies_parentH1
#print axioms merge2

end MinParentShardMergeTest
