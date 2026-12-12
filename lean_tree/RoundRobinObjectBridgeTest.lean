import BitplaneFixedColoringReflection
import RoundRobinPairAlgebraNat

namespace RoundRobinObjectBridge

open E19Split E19AtomicMask BitplaneFixedColoringReflection
open RoundRobinPairAlgebraNat

theorem endpoint_eq_of_decode_pairMask_intersect
    {a b c d : Fin 13}
    (hmeet : (decode 13 (pairMask (a.val, b.val)) ∩
      decode 13 (pairMask (c.val, d.val))).Nonempty) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  rcases hmeet with ⟨x, hx⟩
  rw [Finset.mem_inter] at hx
  have hxab := (mem_decode_pairMask_fin a b x).mp hx.1
  have hxcd := (mem_decode_pairMask_fin c d x).mp hx.2
  rcases hxab with rfl | rfl <;> rcases hxcd with h | h <;> simp [h]

theorem decode_pairMask_eq_of_sameUnorderedPair
    {a b c d : Fin 13}
    (h : sameUnorderedPair a.val b.val c.val d.val) :
    decode 13 (pairMask (a.val, b.val)) = decode 13 (pairMask (c.val, d.val)) := by
  rcases h with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · have hac' : a = c := Fin.ext hac
    have hbd' : b = d := Fin.ext hbd
    subst c
    subst d
    rfl
  · have had' : a = d := Fin.ext had
    have hbc' : b = c := Fin.ext hbc
    subst d
    subst c
    ext x
    simp [mem_decode_pairMask_fin, or_comm]

theorem cyclic_pair_color_ne_of_intersect_of_distinct_decode
    {a b c d : Fin 13}
    (hmeet : (decode 13 (pairMask (a.val, b.val)) ∩
      decode 13 (pairMask (c.val, d.val))).Nonempty)
    (hne : decode 13 (pairMask (a.val, b.val)) ≠
      decode 13 (pairMask (c.val, d.val))) :
    (a.val + b.val) % 13 ≠ (c.val + d.val) % 13 := by
  intro hcolor
  apply hne
  apply decode_pairMask_eq_of_sameUnorderedPair
  have hshareFin := endpoint_eq_of_decode_pairMask_intersect hmeet
  have hshareNat : a.val = c.val ∨ a.val = d.val ∨ b.val = c.val ∨ b.val = d.val := by
    rcases hshareFin with h | h | h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (Or.inl (congrArg Fin.val h))
    · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val h)))
  exact cyclic_pair_eq_of_intersect_mod13 a.isLt b.isLt c.isLt d.isLt hcolor hshareNat

#print axioms endpoint_eq_of_decode_pairMask_intersect
#print axioms cyclic_pair_color_ne_of_intersect_of_distinct_decode

end RoundRobinObjectBridge
