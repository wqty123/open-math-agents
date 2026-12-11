import SAT2023EFLInterface

/-!
# Bigline-completion interface for finite dense H4

This file formalizes the small encoding object: only the large lines are explicit.
The remaining pair lines are exactly the uncovered two-subsets of the 13 vertices.
-/

namespace SAT2023EFLInterface

open FiniteH4ExactLeafInterface

/-- All unordered pairs of the 13 vertices. -/
def allPairs13 : Finset (Finset (Fin 13)) :=
  Finset.univ.powersetCard 2

/-- The pairs not covered by any explicit big line. -/
def uncoveredPairs (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  allPairs13.filter fun p => ∀ b ∈ B, ¬ p ⊆ b

/-- The complete line family obtained by adding every uncovered pair as a pair line. -/
def biglineCompletion (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  B ∪ uncoveredPairs B

lemma card_inter_le_one_of_card_two_ne {p q : Finset (Fin 13)}
    (hp : p.card = 2) (hq : q.card = 2) (hne : p ≠ q) :
    (p ∩ q).card ≤ 1 := by
  classical
  by_contra h
  have hge : 2 ≤ (p ∩ q).card := by omega
  have hpeq : p ∩ q = p := by
    apply Finset.eq_of_subset_of_card_le (Finset.inter_subset_left)
    rw [hp]
    exact hge
  have hqeq : p ∩ q = q := by
    apply Finset.eq_of_subset_of_card_le (Finset.inter_subset_right)
    rw [hq]
    exact hge
  exact hne (hpeq.symm.trans hqeq)

lemma card_inter_le_one_of_big_uncovered_pair
    {b p : Finset (Fin 13)} (hp : p.card = 2)
    (hunc : ¬ p ⊆ b) : (b ∩ p).card ≤ 1 := by
  classical
  by_contra h
  have hge : 2 ≤ (b ∩ p).card := by omega
  have hpeq : b ∩ p = p := by
    apply Finset.eq_of_subset_of_card_le (Finset.inter_subset_right)
    rw [hp]
    exact hge
  apply hunc
  intro x hx
  have hxi : x ∈ b ∩ p := by
    rwa [← hpeq] at hx
  exact (Finset.mem_inter.mp hxi).1

/-- If the explicit big lines are linear, have sizes 3–5, then their uncovered-pair
completion is a complete linear space on 13 vertices. -/
theorem linearSpace13_biglineCompletion
    (B : Finset (Finset (Fin 13)))
    (hsize : ∀ b ∈ B, 3 ≤ b.card ∧ b.card ≤ 5)
    (hlin : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a ∩ b).card ≤ 1) :
    LinearSpace13 (biglineCompletion B) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [biglineCompletion, Finset.mem_union] at hx
    rcases hx with hxB | hxP
    · have h := hsize x hxB
      omega
    · rw [uncoveredPairs, Finset.mem_filter] at hxP
      rw [allPairs13, Finset.mem_powersetCard] at hxP
      rw [hxP.1.2]
  · intro x hx y hy hne
    rw [biglineCompletion, Finset.mem_union] at hx hy
    rcases hx with hxB | hxP <;> rcases hy with hyB | hyP
    · exact hlin x hxB y hyB hne
    · rw [uncoveredPairs, Finset.mem_filter] at hyP
      rw [allPairs13, Finset.mem_powersetCard] at hyP
      exact card_inter_le_one_of_big_uncovered_pair hyP.1.2 (hyP.2 x hxB)
    · rw [uncoveredPairs, Finset.mem_filter] at hxP
      rw [allPairs13, Finset.mem_powersetCard] at hxP
      rw [Finset.inter_comm]
      exact card_inter_le_one_of_big_uncovered_pair hxP.1.2 (hxP.2 y hyB)
    · rw [uncoveredPairs, Finset.mem_filter] at hxP hyP
      rw [allPairs13, Finset.mem_powersetCard] at hxP hyP
      exact card_inter_le_one_of_card_two_ne hxP.1.2 hyP.1.2 hne
  · intro i j hij
    let p : Finset (Fin 13) := {i, j}
    have hpcard : p.card = 2 := by simp [p, hij]
    have hpall : p ∈ allPairs13 := by
      rw [allPairs13, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hpcard⟩
    by_cases hcov : ∃ b ∈ B, p ⊆ b
    · obtain ⟨b, hb, hpb⟩ := hcov
      refine ⟨b, ?_, ?_, ?_⟩
      · rw [biglineCompletion, Finset.mem_union]
        exact Or.inl hb
      · exact hpb (by simp [p])
      · exact hpb (by simp [p])
    · refine ⟨p, ?_, by simp [p], by simp [p]⟩
      rw [biglineCompletion, Finset.mem_union]
      right
      rw [uncoveredPairs, Finset.mem_filter]
      refine ⟨hpall, ?_⟩
      intro b hb hpb
      exact hcov ⟨b, hb, hpb⟩


/-- The explicitly represented lines of a complete linear space: exactly its lines of size at least 3. -/
def bigLinesOf (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun a => 3 ≤ a.card

/-- Exact inverse correspondence: completing the big lines of any complete linear space
reconstructs the original space.  Thus a dense-H4 object and its explicit big-line core carry
exactly the same information. -/
theorem biglineCompletion_bigLinesOf_eq
    (L : Finset (Finset (Fin 13))) (hL : LinearSpace13 L) :
    biglineCompletion (bigLinesOf L) = L := by
  classical
  obtain ⟨hsize, hlin, hcov⟩ := hL
  apply Finset.ext
  intro x
  constructor
  · intro hx
    rw [biglineCompletion, Finset.mem_union] at hx
    rcases hx with hxB | hxP
    · rw [bigLinesOf, Finset.mem_filter] at hxB
      exact hxB.1
    · rw [uncoveredPairs, Finset.mem_filter] at hxP
      rw [allPairs13, Finset.mem_powersetCard] at hxP
      have hxcard : x.card = 2 := hxP.1.2
      rw [Finset.card_eq_two] at hxcard
      obtain ⟨i, j, hij, hxij⟩ := hxcard
      have hi : i ∈ x := by rw [hxij]; simp
      have hj : j ∈ x := by rw [hxij]; simp
      obtain ⟨e, heL, hie, hje⟩ := hcov i j hij
      have hxsube : x ⊆ e := by
        intro z hz
        rw [hxij] at hz
        simp at hz
        rcases hz with rfl | rfl
        · exact hie
        · exact hje
      have henotbig : ¬ 3 ≤ e.card := by
        intro hebig
        have heB : e ∈ bigLinesOf L := by
          rw [bigLinesOf, Finset.mem_filter]
          exact ⟨heL, hebig⟩
        exact (hxP.2 e heB) hxsube
      have hecard2 : e.card = 2 := by
        have he2 := hsize e heL
        omega
      have hxeqe : x = e := by
        apply Finset.eq_of_subset_of_card_le hxsube
        rw [hxP.1.2, hecard2]
      rw [hxeqe]
      exact heL
  · intro hxL
    rw [biglineCompletion, Finset.mem_union]
    by_cases hxbig : 3 ≤ x.card
    · left
      rw [bigLinesOf, Finset.mem_filter]
      exact ⟨hxL, hxbig⟩
    · right
      have hx2 : x.card = 2 := by
        have h := hsize x hxL
        omega
      rw [uncoveredPairs, Finset.mem_filter]
      constructor
      · rw [allPairs13, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, hx2⟩
      · intro b hbB hxb
        rw [bigLinesOf, Finset.mem_filter] at hbB
        have hbL := hbB.1
        have hbcard := hbB.2
        have hne : x ≠ b := by
          intro hxb_eq
          subst b
          omega
        have hlinxb := hlin x hxL b hbL hne
        have hinter : x ∩ b = x := by
          rw [Finset.inter_eq_left]
          exact hxb
        rw [hinter, hx2] at hlinxb
        omega

#print axioms linearSpace13_biglineCompletion
#print axioms biglineCompletion_bigLinesOf_eq



/-- Cost of the explicit big-line core, using the dense-H4 cost convention
`C(|e|,2)-1` per big edge. -/
def biglineCost (B : Finset (Finset (Fin 13))) : ℕ :=
  ∑ b ∈ B, (b.card.choose 2 - 1)

/-- Exact cost/count identity for a complete linear space:
`m + cost(big lines) = C(13,2)`.  Thus `m≥55` is exactly `cost≤23`. -/
theorem card_add_biglineCost_eq_78
    (L : Finset (Finset (Fin 13))) (hL : LinearSpace13 L) :
    L.card + biglineCost (bigLinesOf L) = 78 := by
  classical
  have hsum78 := sum_edge_choose_two_eq_78_of_linearSpace13 L hL
  obtain ⟨hsize, -, -⟩ := hL
  have hsplit : (∑ a ∈ L, a.card.choose 2) =
      L.card + ∑ a ∈ L, (a.card.choose 2 - 1) := by
    calc (∑ a ∈ L, a.card.choose 2)
        = ∑ a ∈ L, (1 + (a.card.choose 2 - 1)) := by
          refine Finset.sum_congr rfl ?_
          intro a ha
          have hpos := Nat.choose_pos (hsize a ha)
          omega
      _ = (∑ a ∈ L, (1 : ℕ)) + ∑ a ∈ L, (a.card.choose 2 - 1) := by
          rw [Finset.sum_add_distrib]
      _ = L.card + ∑ a ∈ L, (a.card.choose 2 - 1) := by
          rw [Finset.sum_const]
          simp
  have hfiltercost : (∑ a ∈ L, (a.card.choose 2 - 1)) =
      biglineCost (bigLinesOf L) := by
    calc (∑ a ∈ L, (a.card.choose 2 - 1))
        = ∑ a ∈ L, (if 3 ≤ a.card then a.card.choose 2 - 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro a ha
          by_cases hb : 3 ≤ a.card
          · simp [hb]
          · have h2 : a.card = 2 := by
              have h := hsize a ha
              omega
            simp [h2]
      _ = biglineCost (bigLinesOf L) := by
          rw [biglineCost, bigLinesOf, Finset.sum_filter]
  rw [hsplit, hfiltercost] at hsum78
  exact hsum78

/-- The finite dense-H4 bigline core as a small standalone input object. -/
def DenseBiglineInput (B : Finset (Finset (Fin 13))) : Prop :=
  (∀ b ∈ B, 3 ≤ b.card ∧ b.card ≤ 5) ∧
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a ∩ b).card ≤ 1) ∧
  6 ≤ B.card ∧ B.card ≤ 11 ∧
  12 ≤ (B.biUnion id).card ∧
  biglineCost B ≤ 23

/-- The bigline core extracted from a finite dense-H4 input satisfies every standalone
small-encoding constraint. -/
theorem denseBiglineInput_bigLinesOf
    (L : Finset (Finset (Fin 13))) (hL : LinearSpace13 L)
    (hmax5 : ∀ b ∈ L, b.card ≤ 5)
    (hcard55 : 55 ≤ L.card)
    (hm6 : 6 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hm11 : (L.filter fun b => 3 ≤ b.card).card ≤ 11)
    (hsupport12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card) :
    DenseBiglineInput (bigLinesOf L) := by
  classical
  have hid := card_add_biglineCost_eq_78 L hL
  obtain ⟨hsize, hlin, hcov⟩ := hL
  refine ⟨?_, ?_, hm6, hm11, hsupport12, ?_⟩
  · intro b hb
    rw [bigLinesOf, Finset.mem_filter] at hb
    exact ⟨hb.2, hmax5 b hb.1⟩
  · intro a ha b hb hne
    rw [bigLinesOf, Finset.mem_filter] at ha hb
    exact hlin a ha.1 b hb.1 hne
  · omega

/-- A coloring of all vertex-set lines, with only the lines of the completion relevant. -/
def CompletionProperColoring (B : Finset (Finset (Fin 13)))
    (c : Finset (Fin 13) → Fin 13) : Prop :=
  ∀ a ∈ biglineCompletion B, ∀ b ∈ biglineCompletion B,
    a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

def CompletionColorable (B : Finset (Finset (Fin 13))) : Prop :=
  ∃ c : Finset (Fin 13) → Fin 13, CompletionProperColoring B c

/-- A completion coloring restricted to the subtype of actual lines is an ordinary
13-edge-coloring. -/
theorem edgeColorable13_of_completionColorable_eq
    (L F : Finset (Finset (Fin 13)))
    (hcomp : biglineCompletion F = L)
    (hcol : CompletionColorable F) : EdgeColorable13 L := by
  classical
  obtain ⟨c, hc⟩ := hcol
  refine ⟨fun A => c A.val, ?_⟩
  intro A B hne hint
  have hmA : A.val ∈ biglineCompletion F := by
    rw [hcomp]
    exact A.property
  have hmB : B.val ∈ biglineCompletion F := by
    rw [hcomp]
    exact B.property
  have hneval : A.val ≠ B.val := by
    intro hv
    exact hne (Subtype.ext hv)
  exact hc A.val hmA B.val hmB hneval hint

/-- Computational input for the small encoding: every dense bigline core has a
13-coloring of its uncovered-pair completion. -/
def BiglineCompletionDenseSAT : Prop :=
  ∀ B : Finset (Finset (Fin 13)), DenseBiglineInput B → CompletionColorable B

/-- The small bigline-completion computation closes the exact finite dense-H4 leaf. -/
theorem finiteDenseH4_of_biglineCompletionSAT
    (hsat : BiglineCompletionDenseSAT) : FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  have hL : LinearSpace13 L := ⟨hsize, hlin, hcov⟩
  let B := bigLinesOf L
  have hB : DenseBiglineInput B :=
    denseBiglineInput_bigLinesOf L hL hmax5 hcard55 hm6 hm11 hsupport12
  have hcomp : biglineCompletion B = L := biglineCompletion_bigLinesOf_eq L hL
  exact edgeColorable13_of_completionColorable_eq L B hcomp (hsat B hB)

#print axioms card_add_biglineCost_eq_78
#print axioms denseBiglineInput_bigLinesOf
#print axioms edgeColorable13_of_completionColorable_eq
#print axioms finiteDenseH4_of_biglineCompletionSAT

/-- The big/implicit-pair intersection test used by the small encoding.
Because the pair is uncovered, both endpoints cannot lie in the same big line; hence a
nonempty intersection is exactly the XOR of endpoint incidence. -/
lemma big_uncovered_pair_inter_iff_exactly_one_endpoint
    {b p : Finset (Fin 13)} {u v : Fin 13}
    (hp : p = {u, v}) (huv : u ≠ v)
    (hunc : ¬ p ⊆ b) :
    (b ∩ p).Nonempty ↔
      (u ∈ b ∧ v ∉ b) ∨ (v ∈ b ∧ u ∉ b) := by
  classical
  constructor
  · intro hint
    obtain ⟨w, hw⟩ := hint
    rw [Finset.mem_inter] at hw
    have hwP : w ∈ p := hw.2
    have hwB : w ∈ b := hw.1
    have hwcases : w = u ∨ w = v := by
      rw [hp] at hwP
      simpa using hwP
    rcases hwcases with rfl | rfl
    · left
      refine ⟨hwB, ?_⟩
      intro hvB
      apply hunc
      intro z hz
      rw [hp] at hz
      simp at hz
      rcases hz with rfl | rfl
      · exact hwB
      · exact hvB
    · right
      refine ⟨hwB, ?_⟩
      intro huB
      apply hunc
      intro z hz
      rw [hp] at hz
      simp at hz
      rcases hz with rfl | rfl
      · exact huB
      · exact hwB
  · intro h
    rcases h with ⟨huB, hvB⟩ | ⟨hvB, huB⟩
    · refine ⟨u, ?_⟩
      rw [Finset.mem_inter]
      exact ⟨huB, by rw [hp]; simp⟩
    · refine ⟨v, ?_⟩
      rw [Finset.mem_inter]
      exact ⟨hvB, by rw [hp]; simp⟩

def BigBigConflict (B : Finset (Finset (Fin 13)))
    (c : Finset (Fin 13) → Fin 13) (a b : Finset (Fin 13)) : Prop :=
  a ∈ B ∧ b ∈ B ∧ a ≠ b ∧ c a = c b ∧ (a ∩ b).Nonempty

def BigPairConflict (B : Finset (Finset (Fin 13)))
    (c : Finset (Fin 13) → Fin 13) (b p : Finset (Fin 13)) : Prop :=
  b ∈ B ∧ p ∈ uncoveredPairs B ∧ c b = c p ∧ (b ∩ p).Nonempty

def PairPairConflict (B : Finset (Finset (Fin 13)))
    (c : Finset (Fin 13) → Fin 13) (p q : Finset (Fin 13)) : Prop :=
  p ∈ uncoveredPairs B ∧ q ∈ uncoveredPairs B ∧ p ≠ q ∧
    c p = c q ∧ (p ∩ q).Nonempty

/-- Classified coloring-clause soundness schema for the bigline-completion encoding.
If the completed configuration is not 13-edge-colorable, every complete-line coloring has a
same-color intersecting pair, and that conflict is necessarily big/big, big/pair, or
pair/pair. -/
theorem exists_classified_conflict_of_not_completionColorable
    (B : Finset (Finset (Fin 13)))
    (hnot : ¬ CompletionColorable B) (c : Finset (Fin 13) → Fin 13) :
    (∃ a b, BigBigConflict B c a b) ∨
    (∃ b p, BigPairConflict B c b p) ∨
    (∃ p q, PairPairConflict B c p q) := by
  classical
  have hnproper : ¬ CompletionProperColoring B c := by
    intro hp
    exact hnot ⟨c, hp⟩
  unfold CompletionProperColoring at hnproper
  push Not at hnproper
  obtain ⟨a, ha, b, hb, hne, hint, hceq⟩ := hnproper
  rw [biglineCompletion, Finset.mem_union] at ha hb
  rcases ha with haB | haP <;> rcases hb with hbB | hbP
  · left
    exact ⟨a, b, haB, hbB, hne, hceq, hint⟩
  · right; left
    exact ⟨a, b, haB, hbP, hceq, hint⟩
  · right; left
    refine ⟨b, a, hbB, haP, hceq.symm, ?_⟩
    rwa [Finset.inter_comm]
  · right; right
    exact ⟨a, b, haP, hbP, hne, hceq, hint⟩

#print axioms big_uncovered_pair_inter_iff_exactly_one_endpoint
#print axioms exists_classified_conflict_of_not_completionColorable


/-- Exact big/pair clause witness shape: the pair exists as an uncovered completion line,
has the fixed color of the big line, and exactly one endpoint is incident with the big line. -/
def BigPairEncodingConflict (B : Finset (Finset (Fin 13)))
    (c : Finset (Fin 13) → Fin 13) (b : Finset (Fin 13)) (u v : Fin 13) : Prop :=
  u ≠ v ∧ b ∈ B ∧ ({u, v} : Finset (Fin 13)) ∈ uncoveredPairs B ∧
    c b = c ({u, v} : Finset (Fin 13)) ∧
    ((u ∈ b ∧ v ∉ b) ∨ (v ∈ b ∧ u ∉ b))

/-- The precise encoding-level coloring-clause schema.  Every noncolorable completed
configuration validates every legal coloring clause: its false literals would describe a
proper coloring, so at least one big/big intersection, big/pair exactly-one-endpoint
intersection, or pair/pair shared-vertex witness must be true. -/
theorem exists_encoding_conflict_of_not_completionColorable
    (B : Finset (Finset (Fin 13)))
    (hnot : ¬ CompletionColorable B) (c : Finset (Fin 13) → Fin 13) :
    (∃ a b, BigBigConflict B c a b) ∨
    (∃ b u v, BigPairEncodingConflict B c b u v) ∨
    (∃ p q, PairPairConflict B c p q) := by
  classical
  have h := exists_classified_conflict_of_not_completionColorable B hnot c
  rcases h with hbig | hbp | hpp
  · exact Or.inl hbig
  · rcases hbp with ⟨b, p, hb, hp, hc, hint⟩
    have hpmem : p ∈ uncoveredPairs B := hp
    rw [uncoveredPairs, Finset.mem_filter] at hp
    rw [allPairs13, Finset.mem_powersetCard] at hp
    have hp2 : p.card = 2 := hp.1.2
    rw [Finset.card_eq_two] at hp2
    obtain ⟨u, v, huv, hpurewrite⟩ := hp2
    have huncb : ¬ p ⊆ b := hp.2 b hb
    subst p
    have hxor := (big_uncovered_pair_inter_iff_exactly_one_endpoint
      (by rfl : ({u, v} : Finset (Fin 13)) = {u, v}) huv huncb).mp hint
    exact Or.inr (Or.inl ⟨b, u, v, huv, hb, hpmem, hc, hxor⟩)
  · exact Or.inr (Or.inr hpp)

#print axioms exists_encoding_conflict_of_not_completionColorable

end SAT2023EFLInterface
