import Mathlib

/-!
Kernel-friendly catalog membership: a (not necessarily ordered) binary tree of `ℕ` keys.
Soundness needs no ordering invariant: `KT.mem` returning `true` always means the key occurs
in `KT.toList`; the checker then verifies `T.toList = nodes.map (key ∘ fst)` once (linear).
-/

namespace E19Mem

inductive KT
  | leaf
  | node (l : KT) (k : ℕ) (r : KT)

def KT.mem : KT → ℕ → Bool
  | .leaf, _ => false
  | .node l k r, x => if x < k then l.mem x else if k < x then r.mem x else true

def KT.toList : KT → List ℕ
  | .leaf => []
  | .node l k r => l.toList ++ k :: r.toList

theorem KT.mem_sound : ∀ (T : KT) (x : ℕ), T.mem x = true → x ∈ T.toList
  | .leaf, _, h => by simp [KT.mem] at h
  | .node l k r, x, h => by
    unfold KT.mem at h
    simp only [KT.toList, List.mem_append, List.mem_cons]
    by_cases h1 : x < k
    · rw [if_pos h1] at h; exact Or.inl (KT.mem_sound l x h)
    · rw [if_neg h1] at h
      by_cases h2 : k < x
      · rw [if_pos h2] at h; exact Or.inr (Or.inr (KT.mem_sound r x h))
      · exact Or.inr (Or.inl (by omega))

def key : List ℕ → ℕ
  | [] => 0
  | a :: t => (a + 1) + 256 * key t

theorem key_inj : ∀ (s t : List ℕ), s.all (· < 255) = true → t.all (· < 255) = true →
    key s = key t → s = t
  | [], [], _, _, _ => rfl
  | [], b :: t, _, _, h => by simp [key] at h; omega
  | a :: s, [], _, _, h => by simp [key] at h
  | a :: s, b :: t, hs, ht, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs ht
    simp only [key] at h
    have hab : a = b := by omega
    have hk : key s = key t := by omega
    rw [hab, key_inj s t hs.2 ht.2 hk]

def memK (T : KT) (t : List ℕ) : Bool := t.all (· < 255) && T.mem (key t)

theorem memK_sound {β : Type*} {T : KT} {nodes : List (List ℕ × β)}
    (hT : T.toList = nodes.map (fun nw => key nw.1))
    (hn : nodes.all (fun nw => nw.1.all (· < 255)) = true)
    (t : List ℕ) (h : memK T t = true) : ∃ ws, (t, ws) ∈ nodes := by
  simp only [memK, Bool.and_eq_true] at h
  have hx := KT.mem_sound T _ h.2
  rw [hT, List.mem_map] at hx
  obtain ⟨⟨t0, ws⟩, hm, hk⟩ := hx
  have h0 := List.all_eq_true.mp hn _ hm
  have : t0 = t := key_inj t0 t h0 h.1 hk
  exact ⟨ws, this ▸ hm⟩

def key1024 : List ℕ → ℕ
  | [] => 0
  | a :: t => (a + 1) + 1024 * key1024 t

theorem key1024_inj : ∀ (s t : List ℕ), s.all (· < 1023) = true → t.all (· < 1023) = true →
    key1024 s = key1024 t → s = t
  | [], [], _, _, _ => rfl
  | [], b :: t, _, _, h => by simp [key1024] at h; omega
  | a :: s, [], _, _, h => by simp [key1024] at h
  | a :: s, b :: t, hs, ht, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs ht
    simp only [key1024] at h
    have hab : a = b := by omega
    have hk : key1024 s = key1024 t := by omega
    rw [hab, key1024_inj s t hs.2 ht.2 hk]

def memK1024 (T : KT) (t : List ℕ) : Bool := t.all (· < 1023) && T.mem (key1024 t)

theorem memK1024_sound {β : Type*} {T : KT} {nodes : List (List ℕ × β)}
    (hT : T.toList = nodes.map (fun nw => key1024 nw.1))
    (hn : nodes.all (fun nw => nw.1.all (· < 1023)) = true)
    (t : List ℕ) (h : memK1024 T t = true) : ∃ ws, (t, ws) ∈ nodes := by
  simp only [memK1024, Bool.and_eq_true] at h
  have hx := KT.mem_sound T _ h.2
  rw [hT, List.mem_map] at hx
  obtain ⟨⟨t0, ws⟩, hm, hk⟩ := hx
  have h0 := List.all_eq_true.mp hn _ hm
  have : t0 = t := key1024_inj t0 t h0 h.1 hk
  exact ⟨ws, this ▸ hm⟩


end E19Mem
