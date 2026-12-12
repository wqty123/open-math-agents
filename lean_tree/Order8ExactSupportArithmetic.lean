import Order8PointCliqueExtraction

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace E19Order8CoverCounting
namespace Aggregate

/-- Exact-support arithmetic admissibility.  Unlike the old incidence-minimal support filter,
this uses the actual size-count consequences of support exactly 12 or 13: if `n3,n4,n5` are
the numbers of triple/quadruple/quintuple blocks, then total size plus the number of shared
point-cliques equals total incidence plus exact support. -/
def testSizeCount (q x S n3 n4 n5 : Nat) : Bool :=
  n3 + n4 + n5 == 8 &&
  3*n3 + 4*n4 + 5*n5 + q == x + S &&
  2*n3 + 5*n4 + 9*n5 ≤ 23

def permitsExactSupportArithmetic (v : List Nat) : Bool :=
  let q := aggregateQ v
  let x := aggregateXA v + aggregateXB v
  (List.range 9).any fun n3 =>
    (List.range 9).any fun n4 =>
      (List.range 9).any fun n5 =>
        testSizeCount q x 12 n3 n4 n5 || testSizeCount q x 13 n3 n4 n5

set_option maxRecDepth 100000 in
theorem exactsupport_certificate_data :
    aggregateData.filter permitsExactSupportArithmetic = exceptionalData ∧
    exceptionalData.length = 6 := by
  decide +kernel

#print axioms exactsupport_certificate_data

/-- Quantified exact-support compression: every valid aggregate shape-count vector passing
the exact-support size-count arithmetic filter is one of the same six exceptional vectors. -/
theorem exceptional_aggregate_complete_of_exactsupport
    (aa ab bb aab abb bbb aabb abbb aabbb : Nat)
    (h1 : aa + aab + aabb + aabbb = 5)
    (h2 : bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3)
    (h3 : ab + 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb = 15)
    (hperm : permitsExactSupportArithmetic [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] = true) :
    [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ exceptionalData := by
  have hm : [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ enumAggregates :=
    mem_enumAggregates_of_valid aa ab bb aab abb bbb aabb abbb aabbb h1 h2 h3
  have hmdata : [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ aggregateData := by
    rwa [aggregate_certificate_data.1] at hm
  have hf : [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈
      aggregateData.filter permitsExactSupportArithmetic := by
    rw [List.mem_filter]
    exact ⟨hmdata, hperm⟩
  rwa [exactsupport_certificate_data.1] at hf

#print axioms exceptional_aggregate_complete_of_exactsupport

end Aggregate
end E19Order8CoverCounting

namespace E19Order8CoverCounting
namespace Aggregate

theorem testSizeCount_eq_true_of_eqs
    (q x S n3 n4 n5 : Nat)
    (hcount : n3 + n4 + n5 = 8)
    (hsize : 3*n3 + 4*n4 + 5*n5 + q = x + S)
    (hcost : 2*n3 + 5*n4 + 9*n5 ≤ 23) :
    testSizeCount q x S n3 n4 n5 = true := by
  unfold testSizeCount
  rw [hcount, hsize]
  simp [hcost]

#print axioms testSizeCount_eq_true_of_eqs
end Aggregate
end E19Order8CoverCounting

namespace E19Order8CoverCounting
namespace Aggregate

theorem permitsExactSupportArithmetic_eq_true_of_witness
    (v : List Nat) (n3 n4 n5 S : Nat)
    (h3lt : n3 < 9) (h4lt : n4 < 9) (h5lt : n5 < 9)
    (hS : S = 12 ∨ S = 13)
    (hcount : n3 + n4 + n5 = 8)
    (hsize : 3*n3 + 4*n4 + 5*n5 + aggregateQ v = aggregateXA v + aggregateXB v + S)
    (hcost : 2*n3 + 5*n4 + 9*n5 ≤ 23) :
    permitsExactSupportArithmetic v = true := by
  unfold permitsExactSupportArithmetic
  apply List.any_eq_true.mpr
  refine ⟨n3, List.mem_range.mpr h3lt, ?_⟩
  apply List.any_eq_true.mpr
  refine ⟨n4, List.mem_range.mpr h4lt, ?_⟩
  apply List.any_eq_true.mpr
  refine ⟨n5, List.mem_range.mpr h5lt, ?_⟩
  rcases hS with hS|hS
  · have ht := testSizeCount_eq_true_of_eqs (aggregateQ v) (aggregateXA v + aggregateXB v)
      12 n3 n4 n5 hcount (by simpa [hS] using hsize) hcost
    simp [ht]
  · have ht := testSizeCount_eq_true_of_eqs (aggregateQ v) (aggregateXA v + aggregateXB v)
      13 n3 n4 n5 hcount (by simpa [hS] using hsize) hcost
    simp [ht]

#print axioms permitsExactSupportArithmetic_eq_true_of_witness
end Aggregate
end E19Order8CoverCounting
