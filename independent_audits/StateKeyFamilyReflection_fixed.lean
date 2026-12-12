import StateKeyCore
import E19m.SortedRowEqualityReflection

namespace StateKeyFamilyReflection

open StateKeyCore E19SortedRowEqualityReflection E19AtomicMask E19Sat

/-- Finite family represented by a row-mask list. -/
def keyFamily (rows : List Nat) : Finset (Finset (Fin 13)) :=
  rows.toFinset.image (decode 13)

theorem eq_of_sortedLT_of_toFinset_eq {xs ys : List Nat}
    (hxs : xs.SortedLT) (hys : ys.SortedLT)
    (h : xs.toFinset = ys.toFinset) : xs = ys := by
  have hmem : ∀ a, a ∈ xs ↔ a ∈ ys := by
    intro a
    have hs := congrArg (fun s : Finset Nat => a ∈ s) h
    simpa [List.mem_toFinset] using hs
  exact (List.perm_ext_iff_of_nodup hxs.nodup hys.nodup).2 hmem |>.eq_of_sortedLE
    hxs.sortedLE hys.sortedLE


theorem decode13_inj {a b : Nat} (ha : a < 8192) (hb : b < 8192)
    (h : decode 13 a = decode 13 b) : a = b := by
  have he := congrArg (encode) h
  rw [encode_decode ha, encode_decode hb] at he
  exact he

theorem toFinset_eq_of_image_decode13_eq {xs ys : List Nat}
    (hxlt : ∀ m ∈ xs, m < 8192) (hylt : ∀ m ∈ ys, m < 8192)
    (h : xs.toFinset.image (decode 13) = ys.toFinset.image (decode 13)) :
    xs.toFinset = ys.toFinset := by
  ext x
  constructor
  · intro hx
    have hxl : x ∈ xs := List.mem_toFinset.mp hx
    have himg : decode 13 x ∈ ys.toFinset.image (decode 13) := by
      have : decode 13 x ∈ xs.toFinset.image (decode 13) := by
        exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
      rwa [h] at this
    rcases Finset.mem_image.mp himg with ⟨y,hy,hxy⟩
    have hyl : y ∈ ys := List.mem_toFinset.mp hy
    have hxyNat : x = y := decode13_inj (hxlt x hxl) (hylt y hyl) hxy.symm
    rw [hxyNat]
    exact List.mem_toFinset.mpr hyl
  · intro hx
    have hxl : x ∈ ys := List.mem_toFinset.mp hx
    have himg : decode 13 x ∈ xs.toFinset.image (decode 13) := by
      have : decode 13 x ∈ ys.toFinset.image (decode 13) := by
        exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
      rwa [← h] at this
    rcases Finset.mem_image.mp himg with ⟨y,hy,hxy⟩
    have hyl : y ∈ xs := List.mem_toFinset.mp hy
    have hxyNat : y = x := decode13_inj (hxlt y hyl) (hylt x hxl) hxy
    rw [← hxyNat]
    exact List.mem_toFinset.mpr hyl

/-- Canonical fixed-width state keys are exact representatives of the unordered row family.

Forward direction uses fixed-width key injectivity.  Reverse direction uses canonical
strict sorting plus 13-bit decode injectivity, so no ordering information survives in
the semantic family. -/
theorem encodeState_eq_iff_keyFamily_eq {xs ys : List Nat}
    (hxs : xs.SortedLT) (hys : ys.SortedLT)
    (hxlen : xs.length ≤ SLOTS) (hylen : ys.length ≤ SLOTS)
    (hxlt : ∀ m ∈ xs, m < BASE) (hylt : ∀ m ∈ ys, m < BASE)
    (hxne : ∀ m ∈ xs, m ≠ 0) (hyne : ∀ m ∈ ys, m ≠ 0) :
    encodeState xs = encodeState ys ↔ keyFamily xs = keyFamily ys := by
  constructor
  · intro hkey
    have hrows := encodeState_injective hxlen hylen hxlt hylt hxne hyne hkey
    rw [keyFamily, keyFamily, hrows]
  · intro hfam
    unfold keyFamily at hfam
    have hsets := toFinset_eq_of_image_decode13_eq hxlt hylt hfam
    have hrows := eq_of_sortedLT_of_toFinset_eq hxs hys hsets
    rw [hrows]

#print axioms encodeState_eq_iff_keyFamily_eq

end StateKeyFamilyReflection
