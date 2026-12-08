import OMAStatements.S_mo_349926
import Mathlib

namespace OMA.Aux349926

open Finset

open scoped commutatorElement

abbrev A5 := alternatingGroup (Fin 5)

abbrev S (m : ℕ) := Fin m → A5

instance instFact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

structure G (m : ℕ) where
  v : S m → ZMod 7
  s : S m
  hv : ∑ x, v x = 0

variable {m : ℕ}

lemma G.ext' {a b : G m} (h1 : a.v = b.v) (h2 : a.s = b.s) : a = b := by
  cases a
  cases b
  simp only at h1 h2
  subst h1
  subst h2
  rfl

lemma sum_shift (w : S m → ZMod 7) (t : S m) : ∑ x, w (t * x) = ∑ x, w x :=
  Fintype.sum_equiv (Equiv.mulLeft t) _ _ (fun _ => rfl)

instance instMulG : Mul (G m) := ⟨fun a b => ⟨fun x => a.v x + b.v (a.s⁻¹ * x), a.s * b.s, by
  rw [Finset.sum_add_distrib, a.hv, sum_shift b.v, b.hv, add_zero]⟩⟩

instance instOneG : One (G m) := ⟨⟨fun _ => 0, 1, by simp⟩⟩

instance instInvG : Inv (G m) := ⟨fun a => ⟨fun x => - a.v (a.s * x), a.s⁻¹, by
  rw [Finset.sum_neg_distrib, sum_shift a.v, a.hv, neg_zero]⟩⟩

instance instGroupG : Group (G m) := Group.ofLeftAxioms
  (fun a b c => G.ext' (funext fun x => by
    show a.v x + b.v (a.s⁻¹ * x) + c.v ((a.s * b.s)⁻¹ * x) =
      a.v x + (b.v (a.s⁻¹ * x) + c.v (b.s⁻¹ * (a.s⁻¹ * x)))
    rw [mul_inv_rev, mul_assoc, add_assoc]) (mul_assoc _ _ _))
  (fun a => G.ext' (funext fun x => by
    show (0 : ZMod 7) + a.v ((1 : S m)⁻¹ * x) = a.v x
    rw [inv_one, one_mul, zero_add]) (one_mul _))
  (fun a => G.ext' (funext fun x => by
    show - a.v (a.s * x) + a.v ((a.s⁻¹)⁻¹ * x) = 0
    rw [inv_inv, neg_add_cancel]) (inv_mul_cancel _))

lemma mul_v (a b : G m) (x : S m) : (a * b).v x = a.v x + b.v (a.s⁻¹ * x) := rfl
lemma mul_s (a b : G m) : (a * b).s = a.s * b.s := rfl
lemma one_v (x : S m) : (1 : G m).v x = 0 := rfl
lemma one_s : (1 : G m).s = 1 := rfl
lemma inv_v (a : G m) (x : S m) : a⁻¹.v x = - a.v (a.s * x) := rfl
lemma inv_s (a : G m) : a⁻¹.s = a.s⁻¹ := rfl

instance instFiniteG : Finite (G m) :=
  Finite.of_injective (fun a : G m => (a.v, a.s))
    (fun _ _ h => G.ext' (congrArg Prod.fst h) (congrArg Prod.snd h))

lemma card_ne : (Fintype.card (S m) : ZMod 7) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have h60 : Fintype.card A5 = 60 := by
    rw [card_alternatingGroup, Fintype.card_fin]
    rfl
  have h1 : Fintype.card (S m) = 60 ^ m := by
    rw [Fintype.card_fun, h60, Fintype.card_fin]
  rw [h1] at h
  have h2 : 7 ∣ 60 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h
  omega

def ofS (t : S m) : G m := ⟨fun _ => 0, t, by simp⟩

def TH (H : Subgroup (G m)) : AddSubgroup (S m → ZMod 7) where
  carrier := {w | ∃ h : ∑ x, w x = 0, (⟨w, 1, h⟩ : G m) ∈ H}
  zero_mem' := ⟨by simp, H.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simp [Finset.sum_add_distrib, ha, hb], ?_⟩
    have h := H.mul_mem ha' hb'
    have e : (⟨a + b, 1, by simp [Finset.sum_add_distrib, ha, hb]⟩ : G m) =
        (⟨a, 1, ha⟩ : G m) * ⟨b, 1, hb⟩ :=
      G.ext' (funext fun x => by
        show a x + b x = a x + b ((1 : S m)⁻¹ * x)
        rw [inv_one, one_mul]) (by
        show (1 : S m) = 1 * 1
        rw [one_mul])
    rw [e]
    exact h
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨by simp [Finset.sum_neg_distrib, ha], ?_⟩
    have h := H.inv_mem ha'
    have e : (⟨-a, 1, by simp [Finset.sum_neg_distrib, ha]⟩ : G m) = (⟨a, 1, ha⟩ : G m)⁻¹ :=
      G.ext' (funext fun x => by
        show - a x = - a ((1 : S m) * x)
        rw [one_mul]) (by
        show (1 : S m) = 1⁻¹
        rw [inv_one])
    rw [e]
    exact h

lemma avg (T : AddSubgroup (S m → ZMod 7)) (u : S m → ZMod 7) (hu : ∑ x, u x = 0)
    (h : ∀ t : S m, (fun x => u x - u (t⁻¹ * x)) ∈ T) : u ∈ T := by
  have hsum : (∑ t : S m, fun x => u x - u (t⁻¹ * x)) =
      fun x => (Fintype.card (S m) : ZMod 7) * u x := by
    funext x
    rw [Finset.sum_apply, Finset.sum_sub_distrib]
    have h2 : ∑ t : S m, u (t⁻¹ * x) = 0 := by
      rw [← hu]
      exact Fintype.sum_equiv ((Equiv.inv (S m)).trans (Equiv.mulRight x)) _ _ (fun _ => rfl)
    rw [h2, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (S m) : ZMod 7) ≠ 0 := card_ne
  have hmem : (fun x => (Fintype.card (S m) : ZMod 7) * u x) ∈ T := by
    rw [← hsum]
    exact T.sum_mem (fun t _ => h t)
  have e : u = ((Fintype.card (S m) : ZMod 7)⁻¹).val •
      (fun x => (Fintype.card (S m) : ZMod 7) * u x) := by
    funext x
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, ← mul_assoc, inv_mul_cancel₀ hc,
      one_mul]
  rw [e]
  exact T.nsmul_mem hmem _

lemma ofS_v (t x : S m) : (ofS t : G m).v x = 0 := rfl
lemma ofS_s (t : S m) : (ofS t : G m).s = t := rfl

lemma comm_v (a : G m) (ha : a.s = 1) (t : S m) (x : S m) :
    (a * ofS t * a⁻¹ * (ofS t)⁻¹).v x = a.v x - a.v (t⁻¹ * x) := by
  simp only [mul_v, mul_s, inv_v, inv_s, ha, ofS_v, ofS_s, one_mul, inv_one, add_zero, neg_zero]
  ring

lemma comm_s (a : G m) (ha : a.s = 1) (t : S m) :
    (a * ofS t * a⁻¹ * (ofS t)⁻¹).s = 1 := by
  simp only [mul_s, inv_s, ha, ofS_s, one_mul, inv_one, mul_one, mul_inv_cancel]

def v0 (m : ℕ) : S m → ZMod 7 :=
  fun x => if x = 1 then (Fintype.card (S m) : ZMod 7) - 1 else -1

lemma v0_sum : ∑ x, v0 m x = 0 := by
  have h : ∀ x, v0 m x = (if x = 1 then (Fintype.card (S m) : ZMod 7) else 0) - 1 := by
    intro x
    unfold v0
    split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_self]

def g0 (m : ℕ) : G m := ⟨v0 m, 1, v0_sum⟩

lemma g0_mem : g0 m ∈ commutator (G m) := by
  have h := avg (TH (commutator (G m))) (v0 m) v0_sum (fun t => by
    have hsum : ∑ x, (v0 m x - v0 m (t⁻¹ * x)) = 0 := by
      rw [Finset.sum_sub_distrib, sum_shift (v0 m), sub_self]
    refine ⟨hsum, ?_⟩
    have e : (⟨fun x => v0 m x - v0 m (t⁻¹ * x), 1, hsum⟩ : G m) = ⁅g0 m, ofS t⁆ := by
      rw [commutatorElement_def]
      exact G.ext' (funext fun x => (comm_v (g0 m) rfl t x).symm) (comm_s (g0 m) rfl t).symm
    rw [e]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  obtain ⟨_, hmem⟩ := h
  exact hmem

def Lam (j k : Fin m) (y : S m) (w : S m → ZMod 7) : ZMod 7 :=
  ∑ d ∈ Finset.univ.filter (fun d : S m => d j = d k), (w d - w (d * y))

lemma Lam_mul (j k : Fin m) (y : S m) (a b : G m) (ha : a.s j = a.s k) :
    Lam j k y (a * b).v = Lam j k y a.v + Lam j k y b.v := by
  unfold Lam
  have h1 : ∑ d ∈ Finset.univ.filter (fun d : S m => d j = d k),
      (b.v (a.s⁻¹ * d) - b.v (a.s⁻¹ * (d * y))) =
      ∑ d ∈ Finset.univ.filter (fun d : S m => d j = d k), (b.v d - b.v (d * y)) := by
    refine Finset.sum_equiv (Equiv.mulLeft a.s⁻¹) ?_ ?_
    · intro d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, Pi.mul_apply,
        Pi.inv_apply]
      rw [ha]
      exact (mul_right_inj _).symm
    · intro d _
      simp only [Equiv.coe_mulLeft, mul_assoc]
  rw [← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_v, mul_v]
  ring

lemma Lam_one (j k : Fin m) (y : S m) : Lam j k y (1 : G m).v = 0 := by
  unfold Lam
  exact Finset.sum_eq_zero (fun d _ => by rw [one_v, one_v, sub_zero])

def PD (j k : Fin m) (y : S m) : Submonoid (G m) where
  carrier := {g | g.s j = g.s k ∧ Lam j k y g.v = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [mul_s, Pi.mul_apply, Pi.mul_apply, ha, hb],
      by rw [Lam_mul j k y a b ha, ha', hb', add_zero]⟩
  one_mem' := ⟨rfl, Lam_one j k y⟩

lemma comm_PD (j k : Fin m) (y : S m) (a b : G m) (ha : a.s j = a.s k) (hb : b.s j = b.s k) :
    a * b * a⁻¹ * b⁻¹ ∈ PD j k y := by
  have hinv : ∀ c : G m, c.s j = c.s k → Lam j k y c⁻¹.v = - Lam j k y c.v := by
    intro c hc
    have h1 := Lam_mul j k y c c⁻¹ hc
    rw [mul_inv_cancel, Lam_one] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have hab : (a * b).s j = (a * b).s k := by rw [mul_s, Pi.mul_apply, Pi.mul_apply, ha, hb]
  have haba : (a * b * a⁻¹).s j = (a * b * a⁻¹).s k := by
    rw [mul_s, Pi.mul_apply, Pi.mul_apply, hab, inv_s, Pi.inv_apply, Pi.inv_apply, ha]
  refine ⟨by rw [mul_s, Pi.mul_apply, Pi.mul_apply, haba, inv_s, Pi.inv_apply, Pi.inv_apply, hb],
    ?_⟩
  rw [Lam_mul j k y _ _ haba, Lam_mul j k y _ _ hab, Lam_mul j k y _ _ ha, hinv a ha, hinv b hb]
  ring

lemma Lam_g0 (j k : Fin m) (y : S m) (hy : y j ≠ y k) :
    Lam j k y (g0 m).v = (Fintype.card (S m) : ZMod 7) := by
  unfold Lam
  have h1 : ∀ d ∈ Finset.univ.filter (fun d : S m => d j = d k),
      (g0 m).v d - (g0 m).v (d * y) = if d = 1 then (Fintype.card (S m) : ZMod 7) else 0 := by
    intro d hd
    have hdjk : d j = d k := (Finset.mem_filter.1 hd).2
    have hne : d * y ≠ 1 := by
      intro h
      have hj := congrFun h j
      have hk := congrFun h k
      rw [Pi.mul_apply, Pi.one_apply] at hj hk
      apply hy
      rw [hdjk] at hj
      exact mul_left_cancel (hj.trans hk.symm)
    show v0 m d - v0 m (d * y) = _
    unfold v0
    rw [if_neg hne]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', if_pos]
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩

lemma not_prod (n : ℕ) (hm : Fintype.card ((Fin n → A5) × (Fin n → A5)) < m)
    (a b : Fin n → G m) :
    g0 m ≠ (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod := by
  intro h
  obtain ⟨j, k, hjk, hkey⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin m => ((fun i => (a i).s j), (fun i => (b i).s j)))
    (by rw [Fintype.card_fin]; exact hm)
  have ha : ∀ i, (a i).s j = (a i).s k := fun i => congrFun (congrArg Prod.fst hkey) i
  have hb : ∀ i, (b i).s j = (b i).s k := fun i => congrFun (congrArg Prod.snd hkey) i
  obtain ⟨t, ht⟩ := exists_ne (1 : A5)
  have hy : (Pi.mulSingle j t : S m) j ≠ (Pi.mulSingle j t : S m) k := by
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hjk.symm]
    exact ht
  have hP : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod ∈
      PD j k (Pi.mulSingle j t) := by
    apply Submonoid.list_prod_mem
    intro x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact comm_PD j k _ (a i) (b i) (ha i) (hb i)
  rw [← h] at hP
  have h2 := hP.2
  rw [Lam_g0 j k _ hy] at h2
  exact card_ne h2

lemma comm_mem_of_center (N : Subgroup (G m)) [N.Normal] (z : G m)
    (hq : (z : G m ⧸ N) ∈ Subgroup.center (G m ⧸ N)) (g : G m) : z * g * z⁻¹ * g⁻¹ ∈ N := by
  rw [← QuotientGroup.eq_one_iff]
  have h := Subgroup.mem_center_iff.1 hq (g : G m ⧸ N)
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    QuotientGroup.mk_inv, ← h]
  group

def Ni (N : Subgroup (G m)) (i : Fin m) : Subgroup A5 where
  carrier := {c | ∃ g ∈ N, g.s = Pi.mulSingle i c}
  one_mem' := ⟨1, N.one_mem, by rw [Pi.mulSingle_one]; rfl⟩
  mul_mem' := by
    rintro c c' ⟨g, hg, hgs⟩ ⟨g', hg', hgs'⟩
    exact ⟨g * g', N.mul_mem hg hg', by rw [mul_s, hgs, hgs', ← Pi.mulSingle_mul]⟩
  inv_mem' := by
    rintro c ⟨g, hg, hgs⟩
    exact ⟨g⁻¹, N.inv_mem hg, by rw [inv_s, hgs, ← Pi.mulSingle_inv]⟩

instance Ni_normal (N : Subgroup (G m)) [hN : N.Normal] (i : Fin m) : (Ni N i).Normal := ⟨by
  rintro c ⟨g, hg, hgs⟩ b
  refine ⟨ofS (Pi.mulSingle i b) * g * (ofS (Pi.mulSingle i b))⁻¹, hN.conj_mem g hg _, ?_⟩
  rw [mul_s, mul_s, inv_s, hgs, ofS_s, Pi.mulSingle_mul, Pi.mulSingle_mul, Pi.mulSingle_inv]⟩

lemma center_quot (N : Subgroup (G m)) [hN : N.Normal] : Subgroup.center (G m ⧸ N) = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  rw [Subgroup.mem_bot]
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
  rw [QuotientGroup.eq_one_iff]
  have hcoord : ∀ i : Fin m, z.s i ∈ Ni N i := by
    intro i
    by_cases h1 : z.s i = 1
    · rw [h1]
      exact (Ni N i).one_mem
    · have hnc : z.s i ∉ Subgroup.center A5 := by
        rw [alternatingGroup.center_eq_bot (by simp), Subgroup.mem_bot]
        exact h1
      have hex : ∃ b : A5, b * z.s i ≠ z.s i * b := by
        by_contra hcon
        exact hnc (Subgroup.mem_center_iff.2 fun g => by_contra fun h => hcon ⟨g, h⟩)
      obtain ⟨b, hb⟩ := hex
      have hmem := comm_mem_of_center N z hq (ofS (Pi.mulSingle i b))
      have hc0 : z.s i * b * (z.s i)⁻¹ * b⁻¹ ∈ Ni N i := by
        refine ⟨_, hmem, ?_⟩
        rw [mul_s, mul_s, mul_s, inv_s, inv_s, ofS_s]
        funext i'
        by_cases hi : i' = i
        · subst hi
          simp [Pi.mulSingle_eq_same]
        · simp [Pi.mulSingle_eq_of_ne hi]
      have hne : z.s i * b * (z.s i)⁻¹ * b⁻¹ ≠ 1 := by
        intro h
        apply hb
        have h3 := congrArg (fun w => w * b * z.s i) h
        simp only [one_mul, inv_mul_cancel_right] at h3
        exact h3.symm
      rcases (Ni_normal N i).eq_bot_or_eq_top with hbot | htop
      · exfalso
        rw [hbot, Subgroup.mem_bot] at hc0
        exact hne hc0
      · rw [htop]
        exact Subgroup.mem_top _
  have hfin : ∀ T : Finset (Fin m), ∃ g ∈ N, g.s = fun i => if i ∈ T then z.s i else 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, N.one_mem, by funext i; simp [one_s]⟩
    | insert i T hi ih =>
      obtain ⟨g, hg, hgs⟩ := ih
      obtain ⟨gi, hgi, hgis⟩ := hcoord i
      refine ⟨gi * g, N.mul_mem hgi hg, ?_⟩
      rw [mul_s, hgis, hgs]
      funext i'
      by_cases h : i' = i
      · subst h
        simp [Pi.mulSingle_eq_same, hi]
      · simp [h]
  obtain ⟨n0, hn0, hn0s⟩ := hfin Finset.univ
  have hn0s' : n0.s = z.s := by
    rw [hn0s]
    funext i
    simp
  have hz' : ((n0⁻¹ * z : G m) : G m ⧸ N) = (z : G m ⧸ N) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, (QuotientGroup.eq_one_iff n0).2 hn0, inv_one,
      one_mul]
  have hs' : (n0⁻¹ * z).s = 1 := by rw [mul_s, inv_s, hn0s', inv_mul_cancel]
  have hq' : ((n0⁻¹ * z : G m) : G m ⧸ N) ∈ Subgroup.center (G m ⧸ N) := by
    rw [hz']
    exact hq
  have hT : (n0⁻¹ * z).v ∈ TH N := avg (TH N) _ (n0⁻¹ * z).hv (fun t => by
    have hsum : ∑ x, ((n0⁻¹ * z).v x - (n0⁻¹ * z).v (t⁻¹ * x)) = 0 := by
      rw [Finset.sum_sub_distrib, sum_shift, sub_self]
    refine ⟨hsum, ?_⟩
    have e : (⟨fun x => (n0⁻¹ * z).v x - (n0⁻¹ * z).v (t⁻¹ * x), 1, hsum⟩ : G m) =
        (n0⁻¹ * z) * ofS t * (n0⁻¹ * z)⁻¹ * (ofS t)⁻¹ :=
      G.ext' (funext fun x => (comm_v _ hs' t x).symm) (comm_s _ hs' t).symm
    rw [e]
    exact comm_mem_of_center N _ hq' (ofS t))
  obtain ⟨h0, hmem⟩ := hT
  have e2 : (⟨(n0⁻¹ * z).v, 1, h0⟩ : G m) = n0⁻¹ * z := G.ext' rfl hs'.symm
  rw [e2] at hmem
  have h5 := N.mul_mem hn0 hmem
  rwa [mul_inv_cancel_left] at h5

end OMA.Aux349926

open OMA.Aux349926 in
theorem OMA.solution : type_of% @OMA.S_mo_349926.main := by
  intro n
  refine ⟨G (Fintype.card ((Fin n → A5) × (Fin n → A5)) + 1), inferInstance, inferInstance,
    ?_, g0 _, g0_mem, ?_⟩
  · intro N hN
    exact center_quot N
  · rintro ⟨a, b, h⟩
    exact not_prod n (Nat.lt_succ_self _) a b h
