import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (3792 original clauses, 686
learned clauses, 22286 unit-propagation hints, max 96 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a b d ∧ fn a b d = fn a c d) ∨
    (fn a b c = fn a b d ∧ fn a c d = fn b c d) ∨
    (fn a b d = fn a c d ∧ fn a c d = fn b c d)

private def Mono (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a c d → fn a b d = fn a b c) ∧
    (fn a b d = fn b c d → fn a c d = fn a b d) ∧
    (fn a b c = fn b c d → fn a b d = fn a b c)

private def CupCap6 (fn : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    fn a b c = true ∧ fn b c d = true ∧ fn c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    fn a b c = false ∧ fn b c d = false ∧ fn c d e = false ∧ fn d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    fn a x y = true ∧ fn x y b = true ∧ fn a u v = false ∧ fn u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    fn a x b = true ∧ fn a u v = false ∧ fn u v w = false ∧ fn v w b = false)

private lemma mono_of_packet {fn : C} (hp : Packet fn) : Mono fn := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private inductive H
  | A | B | D | E | F | G | I | J | K | L | M | O | Q | R | S | T

private def H.toFin : H → Fin 16
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private def H.toNat : H → Nat
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private lemma H.toFin_val (x : H) : x.toFin.val = x.toNat := by cases x <;> rfl

private def H.ltb (x y : H) : Bool := decide (x.toNat < y.toNat)

private lemma H.lt_of_ltb {x y : H} (h : x.ltb y = true) : x.toFin < y.toFin := by
  change x.toFin.val < y.toFin.val
  rw [H.toFin_val, H.toFin_val]
  exact of_decide_eq_true h

private def H.succ : H → H × Bool
  | .A => (.B, false) | .B => (.D, false) | .D => (.E, false) | .E => (.F, false)
  | .F => (.G, false) | .G => (.I, false) | .I => (.J, false) | .J => (.K, false)
  | .K => (.L, false) | .L => (.M, false) | .M => (.O, false) | .O => (.Q, false)
  | .Q => (.R, false) | .R => (.S, false) | .S => (.T, false) | .T => (.A, true)

private inductive Cid
  | k (x y z : H)

private def cidSucc : Cid → Cid
  | .k x y z =>
      match z.succ with
      | (z', false) => .k x y z'
      | (z', true) =>
          match y.succ with
          | (y', false) => .k x y' z'
          | (y', true) => .k x.succ.1 y' z'

private inductive Lit
  | P (x y z : H)
  | N (x y z : H)

private def evalLit (fn : C) : Lit → Prop
  | .P x y z => fn x.toFin y.toFin z.toFin = true
  | .N x y z => fn x.toFin y.toFin z.toFin = false

private def negLit : Lit → Lit
  | .P x y z => .N x y z
  | .N x y z => .P x y z

private lemma evalLit_negLit (fn : C) (l : Lit) : evalLit fn (negLit l) ↔ ¬ evalLit fn l := by
  cases l <;> simp [evalLit, negLit]

private def EvalCl (fn : C) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, evalLit fn l

-- Generic 16-way node (zero arithmetic!)
private structure V16 (α : Type) where
  xa : α
  xb : α
  xc : α
  xd : α
  xe : α
  xf : α
  xg : α
  xh : α
  xi : α
  xj : α
  xk : α
  xl : α
  xm : α
  xn : α
  xo : α
  xp : α

private def v16Const (v : α) : V16 α := ⟨v,v,v,v,v,v,v,v,v,v,v,v,v,v,v,v⟩

private def v16Get (t : V16 α) : H → α
  | .A => t.xa | .B => t.xb | .D => t.xc | .E => t.xd
  | .F => t.xe | .G => t.xf | .I => t.xg | .J => t.xh
  | .K => t.xi | .L => t.xj | .M => t.xk | .O => t.xl
  | .Q => t.xm | .R => t.xn | .S => t.xo | .T => t.xp

private def v16Set (t : V16 α) (k : H) (v : α) : V16 α :=
  match k with
  | .A => { t with xa := v } | .B => { t with xb := v } | .D => { t with xc := v } | .E => { t with xd := v }
  | .F => { t with xe := v } | .G => { t with xf := v } | .I => { t with xg := v } | .J => { t with xh := v }
  | .K => { t with xi := v } | .L => { t with xj := v } | .M => { t with xk := v } | .O => { t with xl := v }
  | .Q => { t with xm := v } | .R => { t with xn := v } | .S => { t with xo := v } | .T => { t with xp := v }

private lemma v16Get_const (v : α) (k : H) : v16Get (v16Const v) k = v := by cases k <;> rfl

private lemma v16All_set {α : Type} {P : H → α → Prop} {t : V16 α} {k : H} {v : α}
    (ht : ∀ j, P j (v16Get t j)) (hv : P k v) : ∀ j, P j (v16Get (v16Set t k v) j) := by
  intro j
  cases k <;> cases j <;> first | exact hv | exact ht _

-- 3-level 16-way optional trie (maps H × H × H → β with default d)
private inductive T1 (β : Type) | e | n (v : V16 β)
private inductive T2 (β : Type) | e | n (v : V16 (T1 β))
private inductive T3 (β : Type) | e | n (v : V16 (T2 β))

private def t1Get (d : β) : T1 β → H → β
  | .e, _ => d
  | .n v, k => v16Get v k

private def t2Get (d : β) : T2 β → H → H → β
  | .e, _, _ => d
  | .n v, j, k => t1Get d (v16Get v j) k

private def t3Get (d : β) : T3 β → H → H → H → β
  | .e, _, _, _ => d
  | .n v, i, j, k => t2Get d (v16Get v i) j k

private def t1Set (d : β) (t : T1 β) (k : H) (f : β → β) : T1 β :=
  match t with
  | .e => .n (v16Set (v16Const d) k (f d))
  | .n v => .n (v16Set v k (f (v16Get v k)))

private def t2Set (d : β) (t : T2 β) (j k : H) (f : β → β) : T2 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) j (t1Set d .e k f))
  | .n v => .n (v16Set v j (t1Set d (v16Get v j) k f))

private def t3Set (d : β) (t : T3 β) (i j k : H) (f : β → β) : T3 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) i (t2Set d .e j k f))
  | .n v => .n (v16Set v i (t2Set d (v16Get v i) j k f))

private lemma t1Set_pres {β : Type} {d : β} {P : H → β → Prop}
    (hd : ∀ k, P k d) {t : T1 β} (ht : ∀ k, P k (t1Get d t k))
    {k : H} {f : β → β} (hf : P k (f (t1Get d t k))) :
    ∀ k', P k' (t1Get d (t1Set d t k f) k') := by
  cases t with
  | e => exact v16All_set (fun j => by rw [v16Get_const]; exact hd j) hf
  | n v => exact v16All_set ht hf

private lemma t2Set_pres {β : Type} {d : β} {P : H → H → β → Prop}
    (hd : ∀ j k, P j k d) {t : T2 β} (ht : ∀ j k, P j k (t2Get d t j k))
    {j k : H} {f : β → β} (hf : P j k (f (t2Get d t j k))) :
    ∀ j' k', P j' k' (t2Get d (t2Set d t j k f) j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      (fun j' k' => by rw [v16Get_const]; exact hd j' k')
      (t1Set_pres (t := .e) (hd j) (fun k' => hd j k') hf)
  | n v =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      ht (t1Set_pres (hd j) (ht j) hf)

private lemma t3Set_pres {β : Type} {d : β} {P : H → H → H → β → Prop}
    (hd : ∀ i j k, P i j k d) {t : T3 β} (ht : ∀ i j k, P i j k (t3Get d t i j k))
    {i j k : H} {f : β → β} (hf : P i j k (f (t3Get d t i j k))) :
    ∀ i' j' k', P i' j' k' (t3Get d (t3Set d t i j k f) i' j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      (fun i' j' k' => by rw [v16Get_const]; exact hd i' j' k')
      (t2Set_pres (t := .e) (hd i) (fun j' k' => hd i j' k') hf)
  | n v =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      ht (t2Set_pres (hd i) (ht i) hf)

-- Assignment trie: Val records forced polarity for each (a, b, c)
private inductive Val | u | t | f | b

private def valOk (v : Bool) : Val → Prop
  | .u => True
  | .t => v = true
  | .f => v = false
  | .b => False

private def valSetT : Val → Val
  | .u => .t | .t => .t | _ => .b

private def valSetF : Val → Val
  | .u => .f | .f => .f | _ => .b

private def isFalseT : Val → Bool
  | .f => true | .b => true | _ => false

private def isFalseF : Val → Bool
  | .t => true | .b => true | _ => false

private abbrev BT := T3 Val

private def BTValid (fn : C) (bt : BT) : Prop :=
  ∀ i j k, valOk (fn i.toFin j.toFin k.toFin) (t3Get .u bt i j k)

private lemma btValid_e (fn : C) : BTValid fn .e := fun _ _ _ => trivial

private def hasFalse (bt : BT) : Lit → Bool
  | .P i j k => isFalseT (t3Get .u bt i j k)
  | .N i j k => isFalseF (t3Get .u bt i j k)

private def setLit (bt : BT) : Lit → BT
  | .P i j k => t3Set .u bt i j k valSetT
  | .N i j k => t3Set .u bt i j k valSetF

private lemma hasFalse_sound {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hf : hasFalse bt l = true) : ¬ evalLit fn l := by
  cases l with
  | P i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseT] at hf
    | t => simp [hg, isFalseT] at hf
    | f => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok
  | N i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseF] at hf
    | f => simp [hg, isFalseF] at hf
    | t => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok

private lemma btValid_setLit {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hl : evalLit fn l) : BTValid fn (setLit bt l) := by
  cases l with
  | P i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetT] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)
  | N i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetF] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)

-- Clause trie: maps Cid → Option (List Lit)
private abbrev CT := T3 (Option (List Lit))

private def CTValid (fn : C) (ct : CT) : Prop :=
  ∀ i j k, match t3Get none ct i j k with | none => True | some cl => EvalCl fn cl

private lemma ctValid_e (fn : C) : CTValid fn .e := fun _ _ _ => trivial

private def ctGet (ct : CT) : Cid → Option (List Lit)
  | .k x y z => t3Get none ct x y z

private def ctSet (ct : CT) : Cid → List Lit → CT
  | .k x y z, cl => t3Set none ct x y z (fun _ => some cl)

private lemma ctValid_set {fn : C} {ct : CT} {c : Cid} {cl : List Lit}
    (hct : CTValid fn ct) (hev : EvalCl fn cl) : CTValid fn (ctSet ct c cl) := by
  cases c with
  | k x y z =>
    exact t3Set_pres (d := (none : Option (List Lit)))
      (P := fun _ _ _ o => match o with | none => True | some c' => EvalCl fn c')
      (fun _ _ _ => trivial) hct hev

private inductive ScanRes | conf | unit (u : Lit) | open2

private def scanAux (bt : BT) : List Lit → Option Lit → ScanRes
  | [], none => .conf
  | [], some u => .unit u
  | l :: ls, cur =>
      match hasFalse bt l with
      | true => scanAux bt ls cur
      | false =>
          match cur with
          | none => scanAux bt ls (some l)
          | some _ => .open2

private lemma scanAux_some_ne_conf (bt : BT) : ∀ ls u, scanAux bt ls (some u) ≠ .conf
  | [], _ => by simp [scanAux]
  | l :: ls, u => by
    unfold scanAux
    cases hasFalse bt l
    · simp
    · exact scanAux_some_ne_conf bt ls u

private lemma scanAux_conf {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls, scanAux bt ls none = .conf → ∀ l ∈ ls, ¬ evalLit fn l
  | [], _, _, hl => absurd hl List.not_mem_nil
  | l :: ls, hsc, x, hx => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp only [hf] at hsc; exact absurd hsc (scanAux_some_ne_conf bt ls l)
    | true =>
      simp only [hf] at hsc
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact scanAux_conf hv ls hsc x hxs

private lemma scanAux_unit_some {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u0 u, scanAux bt ls (some u0) = .unit u → u = u0 ∧ ∀ l ∈ ls, ¬ evalLit fn l
  | [], u0, u, hsc => by simp [scanAux] at hsc; exact ⟨hsc.symm, fun _ hl => absurd hl List.not_mem_nil⟩
  | l :: ls, u0, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp [hf] at hsc
    | true =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls u0 u hsc
      refine ⟨heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs

private lemma scanAux_unit_none {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u, scanAux bt ls none = .unit u → u ∈ ls ∧ ∀ l ∈ ls, l ≠ u → ¬ evalLit fn l
  | [], u, hsc => by simp [scanAux] at hsc
  | l :: ls, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | true =>
      simp only [hf] at hsc
      obtain ⟨hu, hrest⟩ := scanAux_unit_none hv ls u hsc
      refine ⟨List.Mem.tail _ hu, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs hne
    | false =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls l u hsc
      subst heq
      refine ⟨List.Mem.head _, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hne
      · exact hrest x hxs

private def checkHints (ct : CT) : BT → List Cid → Bool
  | _, [] => false
  | bt, hid :: rest =>
      match ctGet ct hid with
      | none => false
      | some cl =>
          match scanAux bt cl none with
          | .conf => true
          | .unit u => checkHints ct (setLit bt u) rest
          | .open2 => false

private lemma checkHints_sound {fn : C} {ct : CT} (hct : CTValid fn ct) :
    ∀ hints bt, BTValid fn bt → checkHints ct bt hints = true → False
  | [], _, _, hc => by simp [checkHints] at hc
  | hid :: rest, bt, hv, hc => by
    unfold checkHints at hc
    cases hget : ctGet ct hid with
    | none => simp [hget] at hc
    | some cl =>
      simp only [hget] at hc
      have hev : EvalCl fn cl := by cases hid with | k x y z => have := hct x y z; dsimp [ctGet] at hget; rwa [hget] at this
      obtain ⟨w, hwmem, hwev⟩ := hev
      cases hsc : scanAux bt cl none with
      | conf => exact scanAux_conf hv cl hsc w hwmem hwev
      | unit u =>
        simp only [hsc] at hc
        obtain ⟨_, hrest⟩ := scanAux_unit_none hv cl u hsc
        have huev : evalLit fn u := by
          by_cases hwu : w = u
          · rwa [← hwu]
          · exact absurd hwev (hrest w hwmem hwu)
        exact checkHints_sound hct rest (setLit bt u) (btValid_setLit hv huev) hc
      | open2 => simp [hsc] at hc

private def assumeNeg : BT → List Lit → BT
  | bt, [] => bt
  | bt, l :: ls => assumeNeg (setLit bt (negLit l)) ls

private lemma assumeNeg_sound {fn : C} :
    ∀ ls bt, BTValid fn bt → (∀ l ∈ ls, ¬ evalLit fn l) → BTValid fn (assumeNeg bt ls)
  | [], _, hv, _ => hv
  | l :: ls, bt, hv, hne =>
    assumeNeg_sound ls (setLit bt (negLit l))
      (btValid_setLit hv ((evalLit_negLit fn l).mpr (hne l (List.Mem.head _))))
      (fun x hx => hne x (List.Mem.tail _ hx))

private def checkStep (ct : CT) (cl : List Lit) (hints : List Cid) : Bool :=
  checkHints ct (assumeNeg .e cl) hints

private lemma checkStep_sound {fn : C} {ct : CT} (hct : CTValid fn ct)
    {cl : List Lit} {hints : List Cid} (hc : checkStep ct cl hints = true) : EvalCl fn cl := by
  by_contra hne
  have hneg : ∀ l ∈ cl, ¬ evalLit fn l := fun l hl he => hne ⟨l, hl, he⟩
  exact checkHints_sound hct hints (assumeNeg .e cl) (assumeNeg_sound cl .e (btValid_e fn) hneg) hc

-- Original base clause specs using H directly
private inductive OrigSpec
  | m1F (a b c d : H) | m1T (a b c d : H)
  | m2F (a b c d : H) | m2T (a b c d : H)
  | m3F (a b c d : H) | m3T (a b c d : H)
  | k5 (a b c d e : H) | k6 (a b c d e f : H)
  | j44 (a b x y u v : H) | j35 (a b x u v w : H)

private def specClause : OrigSpec → Option (List Lit)
  | .m1F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P a c d, .N a b d] else none
  | .m1T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N a c d, .P a b d] else none
  | .m2F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b d, .P b c d, .N a c d] else none
  | .m2T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b d, .N b c d, .P a c d] else none
  | .m3F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P b c d, .N a b d] else none
  | .m3T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N b c d, .P a b d] else none
  | .k5 a b c d e => if a.ltb b && b.ltb c && c.ltb d && d.ltb e then some [.N a b c, .N b c d, .N c d e] else none
  | .k6 a b c d e f => if a.ltb b && b.ltb c && c.ltb d && d.ltb e && e.ltb f then some [.P a b c, .P b c d, .P c d e, .P d e f] else none
  | .j44 a b x y u v => if a.ltb x && x.ltb y && y.ltb b && a.ltb u && u.ltb v && v.ltb b then some [.N a x y, .N x y b, .P a u v, .P u v b] else none
  | .j35 a b x u v w => if a.ltb x && x.ltb b && a.ltb u && u.ltb v && v.ltb w && w.ltb b then some [.N a x b, .P a u v, .P u v w, .P v w b] else none

private lemma specClause_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) {sp : OrigSpec} {cl : List Lit}
    (hs : specClause sp = some cl) : EvalCl fn cl := by
  cases sp with
  | m1F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m1T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m2F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m2T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m3F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m3T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | k5 a b c d e =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h3 : fn c.toFin d.toFin e.toFin = true := by cases hv : fn c.toFin d.toFin e.toFin; exact absurd ⟨.N c d e, by simp, hv⟩ hne; rfl
      exact hnc (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, h1, h2, h3⟩)
    · cases hs
  | k6 a b c d e f =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hef⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h3 : fn c.toFin d.toFin e.toFin = false := by cases hv : fn c.toFin d.toFin e.toFin; rfl; exact absurd ⟨.P c d e, by simp, hv⟩ hne
      have h4 : fn d.toFin e.toFin f.toFin = false := by cases hv : fn d.toFin e.toFin f.toFin; rfl; exact absurd ⟨.P d e f, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, f.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, H.lt_of_ltb hef, h1, h2, h3, h4⟩))
    · cases hs
  | j44 a b x y u v =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxy⟩, hyb⟩, hau⟩, huv⟩, hvb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin y.toFin = true := by cases hv : fn a.toFin x.toFin y.toFin; exact absurd ⟨.N a x y, by simp, hv⟩ hne; rfl
      have h2 : fn x.toFin y.toFin b.toFin = true := by cases hv : fn x.toFin y.toFin b.toFin; exact absurd ⟨.N x y b, by simp, hv⟩ hne; rfl
      have h3 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h4 : fn u.toFin v.toFin b.toFin = false := by cases hv : fn u.toFin v.toFin b.toFin; rfl; exact absurd ⟨.P u v b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inl ⟨a.toFin, b.toFin, x.toFin, y.toFin, u.toFin, v.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxy, H.lt_of_ltb hyb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvb, h1, h2, h3, h4⟩)))
    · cases hs
  | j35 a b x u v w =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxb⟩, hau⟩, huv⟩, hvw⟩, hwb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin b.toFin = true := by cases hv : fn a.toFin x.toFin b.toFin; exact absurd ⟨.N a x b, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h3 : fn u.toFin v.toFin w.toFin = false := by cases hv : fn u.toFin v.toFin w.toFin; rfl; exact absurd ⟨.P u v w, by simp, hv⟩ hne
      have h4 : fn v.toFin w.toFin b.toFin = false := by cases hv : fn v.toFin w.toFin b.toFin; rfl; exact absurd ⟨.P v w b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inr ⟨a.toFin, b.toFin, x.toFin, u.toFin, v.toFin, w.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvw, H.lt_of_ltb hwb, h1, h2, h3, h4⟩)))
    · cases hs

private def loadInit : CT → Cid → List (List Lit) → CT × Cid
  | ct, idx, [] => (ct, idx)
  | ct, idx, cl :: rest => loadInit (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadInit_sound {fn : C} :
    ∀ cls ct idx, CTValid fn ct → (∀ cl ∈ cls, EvalCl fn cl) → CTValid fn (loadInit ct idx cls).1
  | [], _, _, hct, _ => hct
  | cl :: rest, ct, idx, hct, hev =>
    loadInit_sound rest (ctSet ct idx cl) (cidSucc idx)
      (ctValid_set hct (hev cl (List.Mem.head _)))
      (fun c hc => hev c (List.Mem.tail _ hc))

private def loadSpecs : CT → Cid → List OrigSpec → Option (CT × Cid)
  | ct, idx, [] => some (ct, idx)
  | ct, idx, sp :: rest =>
      match specClause sp with
      | none => none
      | some cl => loadSpecs (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadSpecs_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ sps ct idx ct' idx', CTValid fn ct → loadSpecs ct idx sps = some (ct', idx') → CTValid fn ct'
  | [], ct, idx, ct', idx', hct, hl => by simp [loadSpecs] at hl; obtain ⟨rfl, _⟩ := hl; exact hct
  | sp :: rest, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecs at hl
    cases hsp : specClause sp with
    | none => simp [hsp] at hl
    | some cl =>
      simp only [hsp] at hl
      exact loadSpecs_sound hm hnc rest _ _ ct' idx' (ctValid_set hct (specClause_sound hm hnc hsp)) hl

private inductive SpecTree
  | leaf (xs : List OrigSpec)
  | node (l r : SpecTree)

private def loadSpecTree (ct : CT) (idx : Cid) : SpecTree → Option (CT × Cid)
  | .leaf xs => loadSpecs ct idx xs
  | .node l r =>
      match loadSpecTree ct idx l with
      | none => none
      | some (ct', idx') => loadSpecTree ct' idx' r

private lemma loadSpecTree_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ tr ct idx ct' idx', CTValid fn ct → loadSpecTree ct idx tr = some (ct', idx') → CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', hct, hl => loadSpecs_sound hm hnc xs ct idx ct' idx' hct hl
  | .node l r, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecTree at hl
    cases h1 : loadSpecTree ct idx l with
    | none => simp [h1] at hl
    | some p =>
      simp only [h1] at hl
      exact loadSpecTree_sound hm hnc r p.1 p.2 ct' idx' (loadSpecTree_sound hm hnc l ct idx p.1 p.2 hct h1) hl

private def runSteps : CT → Cid → List (List Lit × List Cid) → Option (CT × Cid × Bool)
  | ct, idx, [] => some (ct, idx, false)
  | ct, idx, (cl, hints) :: rest =>
      match checkStep ct cl hints with
      | false => none
      | true =>
          match cl with
          | [] => some (ct, idx, true)
          | _ :: _ => runSteps (ctSet ct idx cl) (cidSucc idx) rest

private lemma runSteps_sound {fn : C} :
    ∀ st ct idx ct' idx' done, CTValid fn ct →
      runSteps ct idx st = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | [], ct, idx, ct', idx', done, hct, hr => by
    simp [runSteps] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hct
  | (cl, hints) :: rest, ct, idx, ct', idx', done, hct, hr => by
    unfold runSteps at hr
    cases hcs : checkStep ct cl hints with
    | false => simp [hcs] at hr
    | true =>
      simp only [hcs] at hr
      have hev := checkStep_sound hct hcs
      cases cl with
      | nil => obtain ⟨_, hm, _⟩ := hev; exact absurd hm List.not_mem_nil
      | cons l ls => exact runSteps_sound rest _ _ ct' idx' done (ctValid_set hct hev) hr

private inductive StepTree
  | leaf (xs : List (List Lit × List Cid))
  | node (l r : StepTree)

private def runStepTree (ct : CT) (idx : Cid) : StepTree → Option (CT × Cid × Bool)
  | .leaf xs => runSteps ct idx xs
  | .node l r =>
      match runStepTree ct idx l with
      | none => none
      | some (ct', idx', true) => some (ct', idx', true)
      | some (ct', idx', false) => runStepTree ct' idx' r

private lemma runStepTree_sound {fn : C} :
    ∀ tr ct idx ct' idx' done, CTValid fn ct →
      runStepTree ct idx tr = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', done, hct, hr => runSteps_sound xs ct idx ct' idx' done hct hr
  | .node l r, ct, idx, ct', idx', done, hct, hr => by
    unfold runStepTree at hr
    cases h1 : runStepTree ct idx l with
    | none => simp [h1] at hr
    | some p =>
      rcases p with ⟨c1, i1, b1⟩
      simp only [h1] at hr
      have h1s := runStepTree_sound l ct idx c1 i1 b1 hct h1
      cases b1 with
      | true => exact False.elim h1s
      | false => exact runStepTree_sound r c1 i1 ct' idx' done h1s hr

private def checkProof (inits : List (List Lit)) (specs : SpecTree) (st : StepTree) : Bool :=
  let (ct1, i1) := loadInit .e (.k .A .A .A) inits
  match loadSpecTree ct1 i1 specs with
  | none => false
  | some (ct2, i2) =>
      match runStepTree ct2 i2 st with
      | some (_, _, true) => true
      | _ => false

private lemma checkProof_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn)
    {inits : List (List Lit)} {specs : SpecTree} {st : StepTree}
    (hinit : ∀ cl ∈ inits, EvalCl fn cl) (hchk : checkProof inits specs st = true) : False := by
  unfold checkProof at hchk
  have hct1 := loadInit_sound inits .e (.k .A .A .A) (ctValid_e fn) hinit
  cases hs : loadSpecTree (loadInit .e (.k .A .A .A) inits).1 (loadInit .e (.k .A .A .A) inits).2 specs with
  | none => simp [hs] at hchk
  | some p2 =>
    simp only [hs] at hchk
    have hct2 := loadSpecTree_sound hm hnc specs _ _ p2.1 p2.2 hct1 hs
    cases hr : runStepTree p2.1 p2.2 st with
    | none => simp [hr] at hchk
    | some p3 =>
      rcases p3 with ⟨c3, i3, b3⟩
      simp only [hr] at hchk
      cases b3 with
      | false => simp at hchk
      | true => exact runStepTree_sound st p2.1 p2.2 c3 i3 true hct2 hr

open H Lit Cid

private def initClausesT : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [P Q R S], [P M O Q], [N O R S,N D E F], [N O R S], [P L O R], [N G J K,N I O R], [P G J K], [P K M Q]]
private def initClausesF : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [P Q R S], [P M O Q], [N O R S,N D E F], [N O R S], [P L O R], [N G J K,N I O R], [P G J K], [N K M Q]]

private def spT0 : List (OrigSpec) := [
  .m3F A B D E, .m1F A B D F, .m2F A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D I, .m3F A B D I, .m1F A B E F,
  .m2F A B E F, .m1F A B E G, .m1F A B E I, .m3F A B E I, .m1F A B F G, .m1F A B F I, .m3F A B F I, .m3F A B G I,
  .m1T A B I J, .m1T A D E F, .m1F A D E I, .m3F A D E I, .m1T A D E J, .m3F A D E J, .m3T A D E J, .m3F A D E L,
  .m3F A D F G, .m1F A D F I, .m3F A D F I, .m2F A D F J, .m3F A D F J, .m3F A D G I, .m1F A D G J, .m2F A D G J
]
private def spT1 : List (OrigSpec) := [
  .m3F A D G J, .m3T A D G L, .m3T A D I J, .m3T A D J K, .m3F A E F I, .m1F A E F J, .m3F A E F J, .m3T A E F J,
  .m3T A E F K, .m3F A E F L, .m3T A E F L, .m3F A E G I, .m1F A E G J, .m3T A E I J, .m3F A F G I, .m3T A F I J,
  .m3F A F I L, .m3T A G I J, .m3F A G J L, .m3F A I J L, .m3F A I J O, .m3F A I L O, .m3F A I M O, .m1F B D E F,
  .m1T B D E F, .m2F B D E F, .m2T B D E F, .m3F B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m2F B D E I
]
private def spT2 : List (OrigSpec) := [
  .m3F B D E I, .m1F B D E J, .m1T B D E J, .m3T B D E J, .m1F B D E L, .m3T B D E L, .m3F B D E O, .m1F B D F G,
  .m1T B D F G, .m3F B D F G, .m3T B D F G, .m1F B D F I, .m3F B D F I, .m1F B D F J, .m1T B D F J, .m2F B D F J,
  .m3F B D F J, .m3T B D F J, .m3F B D F K, .m3F B D F L, .m3T B D F L, .m3F B D F O, .m1F B D G I, .m1F B D G J,
  .m1T B D G J, .m2T B D G K, .m1F B D G L, .m1T B D G L, .m3T B D G L, .m3F B D G O, .m3F B D G S, .m1T B D I J
]
private def spT3 : List (OrigSpec) := [
  .m2T B D I O, .m3T B D I O, .m2F B D I S, .m1T B D J K, .m1F B D J L, .m1T B D J L, .m2F B D J L, .m3F B D J L,
  .m3T B D J L, .m3F B D J M, .m3F B D J O, .m3F B D L O, .m1F B E F G, .m3T B E F G, .m2F B E F I, .m3F B E F I,
  .m3T B E F I, .m1F B E F J, .m1F B E F L, .m3T B E J K, .m1T B E J L, .m2T B E J L, .m3F B F G O, .m1T B F I J,
  .m1T B F J L, .m3T B F J L, .m1T B G J L, .m3F B G J L, .m3T B G J L, .m3F B G J O, .m1F B I J L, .m3F B I J L
]
private def spT4 : List (OrigSpec) := [
  .m3F B I J O, .m3F B I L O, .m3F B I M O, .m1F D E F G, .m1T D E F G, .m2F D E F G, .m2T D E F G, .m3F D E F G,
  .m3T D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I, .m3F D E F I, .m1F D E F J, .m1T D E F J, .m2F D E F J,
  .m2T D E F J, .m3T D E F J, .m1F D E F K, .m2F D E F K, .m2T D E F K, .m3T D E F K, .m1F D E F L, .m1T D E F L,
  .m2F D E F L, .m3F D E F L, .m3T D E F L, .m3F D E F M, .m1T D E F O, .m2F D E F O, .m2T D E F Q, .m3T D E F Q
]
private def spT5 : List (OrigSpec) := [
  .m2F D E G I, .m3F D E G I, .m1F D E G J, .m2F D E G J, .m2T D E G J, .m3F D E G J, .m2F D E G K, .m2T D E G K,
  .m3F D E G K, .m3T D E G K, .m1F D E G L, .m1T D E G L, .m2T D E G L, .m3F D E G L, .m3T D E G L, .m2F D E G O,
  .m3F D E G O, .m2T D E G Q, .m1T D E I J, .m2F D E I J, .m2F D E I O, .m2T D E I O, .m3T D E I O, .m1T D E J K,
  .m2T D E J K, .m3T D E J K, .m1F D E J L, .m1T D E J L, .m2F D E J L, .m3F D E J L, .m3T D E J L, .m1T D E J M
]
private def spT6 : List (OrigSpec) := [
  .m3F D E J M, .m1F D E J O, .m2F D E J O, .m3F D E J O, .m2T D E J Q, .m3T D E J Q, .m1F D E K L, .m3F D E K L,
  .m2T D E K Q, .m3T D E K Q, .m2F D E L O, .m3F D E L O, .m2T D E L Q, .m3T D E L Q, .m1F D F G J, .m1T D F G J,
  .m2F D F G J, .m3F D F G J, .m3T D F G J, .m2T D F G K, .m3F D F G K, .m1F D F G L, .m3F D F G L, .m3T D F G L,
  .m2T D F G Q, .m3T D F G Q, .m3T D F I J, .m1T D F I O, .m2F D F I O, .m2T D F I O, .m3F D F I O, .m3T D F I O
]
private def spT7 : List (OrigSpec) := [
  .m2F D F I R, .m3F D F I R, .m1T D F J K, .m2T D F J K, .m3T D F J K, .m1F D F J L, .m1T D F J L, .m2F D F J L,
  .m3F D F J L, .m3T D F J L, .m2F D F J O, .m3F D F J O, .m2T D F J Q, .m3T D F J Q, .m1F D F K L, .m3T D F K L,
  .m3T D F K O, .m3T D F K Q, .m2F D F L O, .m3F D F L O, .m2T D F L Q, .m1T D G I J, .m3T D G I J, .m1F D G I L,
  .m1T D G I O, .m2F D G I O, .m2T D G I O, .m1F D G J K, .m2T D G J K, .m3T D G J K, .m1F D G J L, .m1T D G J L
]
private def spT8 : List (OrigSpec) := [
  .m2F D G J L, .m3F D G J L, .m3T D G J L, .m1F D G J O, .m2F D G J O, .m3F D G J O, .m1F D G K L, .m3F D G K L,
  .m2T D G K Q, .m3T D G K Q, .m2T D G L M, .m2F D G L O, .m3F D G L O, .m3F D G M O, .m1T D I J L, .m2F D I J L,
  .m3F D I J L, .m1F D I J O, .m2F D I J O, .m3F D I J R, .m1F D I L O, .m3F D I L O, .m2F D I L R, .m3F D I L R,
  .m1F D I M O, .m3F D I M O, .m2F D I O R, .m3F D I O R, .m2F D J K L, .m3F D J K L, .m3F D J K M, .m2T D J K Q
]
private def spT9 : List (OrigSpec) := [
  .m3T D J K Q, .m2T D J L M, .m3F D J L M, .m3T D J L M, .m1F D J L O, .m2F D J L O, .m3F D J L O, .m1T D J L Q,
  .m3T D J M Q, .m3T D J O Q, .m2T D K L Q, .m2F D L M O, .m3T D L M Q, .m1F E F G I, .m3F E F G I, .m1F E F G J,
  .m2F E F G J, .m3F E F G J, .m1F E F G K, .m2T E F G K, .m3F E F G K, .m3T E F G K, .m1F E F G L, .m2T E F G L,
  .m2F E F G O, .m2T E F G Q, .m2F E F G S, .m2T E F I J, .m1T E F I K, .m1F E F I L, .m1T E F I O, .m2F E F I O
]
private def spT10 : List (OrigSpec) := [
  .m1F E F I Q, .m2F E F I R, .m3F E F I S, .m1T E F J K, .m1F E F J L, .m1T E F J L, .m2T E F J L, .m3F E F J L,
  .m3T E F J L, .m1F E F J O, .m2F E F J O, .m3T E F J Q, .m1F E F K L, .m2T E F L M, .m1F E F L O, .m2F E F L O,
  .m3F E F L O, .m1F E F L R, .m2T E F O Q, .m1T E G I J, .m3T E G I J, .m3T E G I K, .m1T E G I O, .m2F E G I O,
  .m2T E G J K, .m3T E G J K, .m1F E G J L, .m1T E G J L, .m2T E G J L, .m3F E G J L, .m1F E G J O, .m2F E G J O
]
private def spT11 : List (OrigSpec) := [
  .m3F E G J O, .m1F E G K L, .m3F E G K L, .m2T E G K Q, .m3T E G K Q, .m1T E G K T, .m2T E G L M, .m2F E G L O,
  .m3F E G L O, .m3T E G L O, .m3F E G S T, .m2F E I J K, .m1F E I J L, .m1T E I J L, .m2F E I J L, .m3F E I J O,
  .m1F E I L O, .m2F E I L O, .m3F E I L O, .m2F E I L R, .m3F E I L R, .m1F E I M O, .m3F E I M O, .m3F E I O Q,
  .m2F E I O R, .m3F E I O R, .m2F E I R S, .m1F E J K L, .m2F E J K L, .m3F E J K L, .m2F E J K O, .m2T E J K Q
]
private def spT12 : List (OrigSpec) := [
  .m3T E J K Q, .m2T E J L M, .m3T E J L M, .m2F E J L O, .m2T E J L O, .m3F E J L O, .m2F E J L R, .m3F E J L R,
  .m1F E J M O, .m3F E J M O, .m2T E J M R, .m3T E J O Q, .m2T E J O R, .m3T E J O R, .m2F E K L O, .m1F E K L Q,
  .m1T E K M Q, .m3T E K M Q, .m3T E K M T, .m2F E L M O, .m3F E L M O, .m3F E L M R, .m3F E M Q R, .m1T F G I J,
  .m3T F G I J, .m3T F G I K, .m1T F G I O, .m3F F G I R, .m1T F G J K, .m2T F G J K, .m3T F G J K, .m1F F G J L
]
private def spT13 : List (OrigSpec) := [
  .m1T F G J L, .m2F F G J L, .m3F F G J L, .m1F F G J O, .m2T F G J Q, .m3T F G J Q, .m1F F G K L, .m2F F G K L,
  .m1F F G K M, .m3F F G K M, .m2F F G K Q, .m2T F G K Q, .m3T F G K Q, .m2F F G L M, .m2F F G L O, .m3F F G L O,
  .m1F F G M O, .m1T F G M Q, .m1T F I J L, .m2F F I J L, .m1F F I J O, .m1T F I J O, .m3F F I J O, .m3T F I J O,
  .m2F F I L M, .m3F F I L M, .m1F F I L O, .m2T F I L O, .m3F F I L O, .m1F F I L R, .m2F F I L R, .m3F F I L R
]
private def spT14 : List (OrigSpec) := [
  .m3F F I M O, .m2F F I O R, .m3F F I O R, .m3F F I O T, .m2F F I S T, .m1F F J K L, .m2F F J K L, .m3F F J K L,
  .m2F F J K M, .m2F F J K Q, .m2T F J K Q, .m3T F J K Q, .m3T F J K R, .m2T F J L M, .m3F F J L M, .m3T F J L M,
  .m1F F J L O, .m2F F J L O, .m3F F J L O, .m2F F J M O, .m2T F J M Q, .m3T F J M Q, .m1F F J M R, .m2T F J O Q,
  .m2T F J O R, .m1T F K L M, .m2T F K L M, .m2F F K L O, .m2T F K L Q, .m1T F K M Q, .m3T F K M Q, .m1T F L M O
]
private def spT15 : List (OrigSpec) := [
  .m2F F L M O, .m2T F L M Q, .m3T F L M Q, .m3T F L M R, .m2T F L O Q, .m2T F L O R, .m3T F L O R, .m2F F M Q R,
  .m3F F M Q R, .m1F F O Q R, .m3F F O Q R, .m1T G I J K, .m1T G I J L, .m3F G I L O, .m3F G I L R, .m3F G I M O,
  .m2F G I O R, .m3F G I O R, .m2F G I S T, .m1T G J K L, .m2F G J K L, .m3T G J K M, .m1T G J K Q, .m2T G J K Q,
  .m3T G J K Q, .m2T G J L M, .m3F G J L M, .m3T G J L M, .m1F G J L O, .m2F G J L O, .m3F G J L O, .m3F G J L Q
]
private def spT16 : List (OrigSpec) := [
  .m2F G J M O, .m2T G J M Q, .m3T G J M Q, .m2T G J O Q, .m2T G J O R, .m1T G K L M, .m3T G K L M, .m1F G K L Q,
  .m2T G K L Q, .m2F G K M O, .m3F G K M O, .m1F G K M Q, .m1T G K M Q, .m2T G K M Q, .m3T G K M Q, .m3T G K M R,
  .m3T G K O Q, .m1T G L M O, .m2F G L M O, .m2F G L M Q, .m3F G L M Q, .m3T G L O R, .m2F G L R S, .m3F G L R S,
  .m3F G O Q R, .m2F I J K L, .m3F I J K L, .m3F I J K M, .m1F I J K O, .m3F I J K Q, .m2F I J L M, .m3F I J L M
]
private def spT17 : List (OrigSpec) := [
  .m2F I J L O, .m3F I J L O, .m1F I J L R, .m2F I J M O, .m2F I L M O, .m1F I L O R, .m2T I L O R, .m3T I L O R,
  .m2T I M O R, .m3T I M O R, .m2F I O R S, .m3F I O R S, .m3F I O R T, .m2F I O S T, .m1F J K L O, .m2F J K M O,
  .m2T J K M Q, .m3T J K M Q, .m1F J K M R, .m1F J L M O, .m1T J L M O, .m2F J L M O, .m3F J L M O, .m3T J L M O,
  .m2T J L M Q, .m3T J L M Q, .m3T J L O R, .m2F J L R S, .m3F J L R S, .m3T J M O S, .m2T J M R S, .m1F J O Q R
]
private def spT18 : List (OrigSpec) := [
  .m3F J O Q R, .m1T K L M O, .m1T K L M Q, .m3T K L M Q, .m1T K L O R, .m3T K L O R, .m2T K M O Q, .m1T K M O R,
  .m3T K M O R, .m1T K M O S, .m2T K M Q T, .m3T K M Q T, .m2T K M R S, .m3T K M R S, .m2T K Q R S, .m3T K Q R S,
  .m2T L M O Q, .m3T L M O Q, .m1F L M Q R, .m3F L M Q R, .m2F L M R S, .m3F L M R S, .m3F L O Q R, .m2T M O Q T,
  .m2F M O R S, .m3F M O R S, .m1F O R S T, .m2F O R S T, .m3F O R S T, .m2T Q R S T, .m3T Q R S T, .k5 A B D E F
]
private def spT19 : List (OrigSpec) := [
  .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E M, .k5 A B D E Q, .k5 A B D F G,
  .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D F L, .k5 A B D F Q, .k5 A B D G K, .k5 A B D G L, .k5 A B D G M,
  .k5 A B D G Q, .k5 A B D I J, .k5 A B D I L, .k5 A B D I O, .k5 A B D J K, .k5 A B D J L, .k5 A B D J M, .k5 A B D J Q,
  .k5 A B D K Q, .k5 A B D L M, .k5 A B D L Q, .k5 A B E F G, .k5 A B E F I, .k5 A B E F K, .k5 A B E F L, .k5 A B E F Q
]
private def spT20 : List (OrigSpec) := [
  .k5 A B E G K, .k5 A B E G L, .k5 A B E G Q, .k5 A B E I J, .k5 A B E J K, .k5 A B E J L, .k5 A B E K Q, .k5 A B E L Q,
  .k5 A B F G K, .k5 A B F G L, .k5 A B F G Q, .k5 A B F I J, .k5 A B F J K, .k5 A B F K Q, .k5 A B F L Q, .k5 A B G I J,
  .k5 A B G J K, .k5 A B G K Q, .k5 A B G L M, .k5 A B J L M, .k5 A D E F G, .k5 A D E F J, .k5 A D E F K, .k5 A D E F L,
  .k5 A D E F Q, .k5 A D E G K, .k5 A D E G L, .k5 A D E G Q, .k5 A D E I J, .k5 A D E J K, .k5 A D E J L, .k5 A D E K Q
]
private def spT21 : List (OrigSpec) := [
  .k5 A D E L M, .k5 A D E L Q, .k5 A D E M Q, .k5 A D F G K, .k5 A D F G L, .k5 A D F G Q, .k5 A D F I J, .k5 A D F J K,
  .k5 A D F K M, .k5 A D F K Q, .k5 A D F L M, .k5 A D F L Q, .k5 A D G I J, .k5 A D G J K, .k5 A D G K Q, .k5 A D G L M,
  .k5 A D G L Q, .k5 A D G M Q, .k5 A D J K Q, .k5 A D J L M, .k5 A D J M Q, .k5 A D K M Q, .k5 A D L M Q, .k5 A E F G K,
  .k5 A E F G L, .k5 A E F G Q, .k5 A E F J K, .k5 A E F J L, .k5 A E F K Q, .k5 A E F L M, .k5 A E F M Q, .k5 A E G I J
]
private def spT22 : List (OrigSpec) := [
  .k5 A E G J K, .k5 A E G K Q, .k5 A E G L M, .k5 A E G M Q, .k5 A E I L M, .k5 A E J K Q, .k5 A E J L M, .k5 A E J O R,
  .k5 A E K L M, .k5 A E L M R, .k5 A F G J K, .k5 A F G K Q, .k5 A F G L M, .k5 A F G M Q, .k5 A F I J L, .k5 A F I O Q,
  .k5 A F J L M, .k5 A G J K Q, .k5 A G J L M, .k5 A G K M Q, .k5 A I J L M, .k5 A J L M Q, .k5 B D E F G, .k5 B D E F J,
  .k5 B D E F K, .k5 B D E F L, .k5 B D E F Q, .k5 B D E G K, .k5 B D E G L, .k5 B D E G Q, .k5 B D E I J, .k5 B D E I O
]
private def spT23 : List (OrigSpec) := [
  .k5 B D E J K, .k5 B D E J L, .k5 B D E J Q, .k5 B D E K Q, .k5 B D E L M, .k5 B D E L Q, .k5 B D E O Q, .k5 B D E O R,
  .k5 B D F G J, .k5 B D F G K, .k5 B D F G L, .k5 B D F G M, .k5 B D F G Q, .k5 B D F I J, .k5 B D F I L, .k5 B D F I O,
  .k5 B D F J K, .k5 B D F J L, .k5 B D F J Q, .k5 B D F K M, .k5 B D F K Q, .k5 B D F L M, .k5 B D F L Q, .k5 B D F M Q,
  .k5 B D F O Q, .k5 B D G I J, .k5 B D G J K, .k5 B D G J L, .k5 B D G J O, .k5 B D G K Q, .k5 B D G L M, .k5 B D G L Q
]
private def spT24 : List (OrigSpec) := [
  .k5 B D G M Q, .k5 B D G O R, .k5 B D I O Q, .k5 B D J K Q, .k5 B D J L M, .k5 B D J L Q, .k5 B D J M Q, .k5 B D J O Q,
  .k5 B D K L M, .k5 B D K M Q, .k5 B D L M Q, .k5 B D L O R, .k5 B E F G J, .k5 B E F G K, .k5 B E F G L, .k5 B E F G Q,
  .k5 B E F I J, .k5 B E F I O, .k5 B E F J K, .k5 B E F J Q, .k5 B E F K Q, .k5 B E F L M, .k5 B E F L Q, .k5 B E G I J,
  .k5 B E G J K, .k5 B E G J L, .k5 B E G K Q, .k5 B E G L M, .k5 B E G L Q, .k5 B E G M Q, .k5 B E I L M, .k5 B E J L M
]
private def spT25 : List (OrigSpec) := [
  .k5 B E J L S, .k5 B E J O Q, .k5 B E J R S, .k5 B E K L M, .k5 B E K M Q, .k5 B E K Q T, .k5 B E L M Q, .k5 B E L O R,
  .k5 B F G I J, .k5 B F G J K, .k5 B F G K Q, .k5 B F G L M, .k5 B F G L Q, .k5 B F G M Q, .k5 B F J K Q, .k5 B F J L M,
  .k5 B F J O Q, .k5 B F K M Q, .k5 B F L M Q, .k5 B G J K Q, .k5 B G J K R, .k5 B G J L M, .k5 B G K M Q, .k5 B G K R S,
  .k5 B G L M Q, .k5 B I J L M, .k5 B J L O R, .k5 B K L M Q, .k5 D E F G J, .k5 D E F G K, .k5 D E F G L, .k5 D E F G Q
]
private def spT26 : List (OrigSpec) := [
  .k5 D E F I J, .k5 D E F I O, .k5 D E F J K, .k5 D E F J L, .k5 D E F J M, .k5 D E F J Q, .k5 D E F K Q, .k5 D E F L M,
  .k5 D E F L O, .k5 D E F L Q, .k5 D E F M Q, .k5 D E F O Q, .k5 D E F O R, .k5 D E G I J, .k5 D E G J K, .k5 D E G J L,
  .k5 D E G K Q, .k5 D E G L M, .k5 D E G L Q, .k5 D E G M Q, .k5 D E G O Q, .k5 D E G O R, .k5 D E J K Q, .k5 D E J K R,
  .k5 D E J L M, .k5 D E J L O, .k5 D E J L Q, .k5 D E J M Q, .k5 D E J M R, .k5 D E J O Q, .k5 D E J O R, .k5 D E K M Q
]
private def spT27 : List (OrigSpec) := [
  .k5 D E K O Q, .k5 D E L M Q, .k5 D E L O Q, .k5 D E L O R, .k5 D E M O Q, .k5 D F G I J, .k5 D F G J K, .k5 D F G J M,
  .k5 D F G K Q, .k5 D F G L M, .k5 D F G L Q, .k5 D F G M Q, .k5 D F G R S, .k5 D F I J L, .k5 D F I L M, .k5 D F I O Q,
  .k5 D F J K Q, .k5 D F J L M, .k5 D F J M Q, .k5 D F J O Q, .k5 D F J R S, .k5 D F K L M, .k5 D F K M Q, .k5 D F K R S,
  .k5 D F L M Q, .k5 D F L M R, .k5 D F L O Q, .k5 D F L O R, .k5 D F M O Q, .k5 D F M R S, .k5 D G I O Q, .k5 D G J K Q
]
private def spT28 : List (OrigSpec) := [
  .k5 D G J K T, .k5 D G J L M, .k5 D G J M Q, .k5 D G J O Q, .k5 D G J O R, .k5 D G J R S, .k5 D G K L M, .k5 D G K M Q,
  .k5 D G K R S, .k5 D G L M Q, .k5 D G L O Q, .k5 D G L O R, .k5 D G M O Q, .k5 D G M Q T, .k5 D G M R S, .k5 D G Q R S,
  .k5 D I J O R, .k5 D I L M Q, .k5 D I L O R, .k5 D J K O Q, .k5 D J K R S, .k5 D J L M Q, .k5 D J L M R, .k5 D J L M S,
  .k5 D J L O Q, .k5 D J L O R, .k5 D J L R S, .k5 D J M O Q, .k5 D J M R S, .k5 D J Q R S, .k5 D K L M Q, .k5 D K M R S
]
private def spT29 : List (OrigSpec) := [
  .k5 D L M O Q, .k5 D L M R S, .k5 D L Q R S, .k5 E F G I J, .k5 E F G J K, .k5 E F G J Q, .k5 E F G K Q, .k5 E F G L M,
  .k5 E F G L Q, .k5 E F G M Q, .k5 E F G R S, .k5 E F I L M, .k5 E F J K Q, .k5 E F J L M, .k5 E F J L Q, .k5 E F J M Q,
  .k5 E F J O Q, .k5 E F J O R, .k5 E F J R S, .k5 E F K M Q, .k5 E F K O Q, .k5 E F K R S, .k5 E F L M Q, .k5 E F L O Q,
  .k5 E F L O R, .k5 E F M R S, .k5 E F O R T, .k5 E G I O Q, .k5 E G J K O, .k5 E G J K Q, .k5 E G J K R, .k5 E G J L M
]
private def spT30 : List (OrigSpec) := [
  .k5 E G J L O, .k5 E G J M Q, .k5 E G J M R, .k5 E G J O Q, .k5 E G J O R, .k5 E G J R S, .k5 E G K M Q, .k5 E G K Q R,
  .k5 E G K Q T, .k5 E G K R S, .k5 E G L M Q, .k5 E G L O R, .k5 E G M O Q, .k5 E G M R S, .k5 E G O R T, .k5 E G Q R S,
  .k5 E I L M Q, .k5 E I L O R, .k5 E I O R T, .k5 E J K O Q, .k5 E J K R S, .k5 E J L M Q, .k5 E J L M R, .k5 E J L O R,
  .k5 E J L R S, .k5 E J M O Q, .k5 E J M Q T, .k5 E J M R S, .k5 E J O R T, .k5 E J Q R S, .k5 E K L M Q, .k5 E K L O R
]
private def spT31 : List (OrigSpec) := [
  .k5 E K M O Q, .k5 E K M Q T, .k5 E K M R S, .k5 E K Q R S, .k5 E L M O Q, .k5 E Q R S T, .k5 F G I L M, .k5 F G J K M,
  .k5 F G J K O, .k5 F G J K Q, .k5 F G J K R, .k5 F G J L M, .k5 F G J L O, .k5 F G J M Q, .k5 F G J M R, .k5 F G J O Q,
  .k5 F G J O R, .k5 F G J R S, .k5 F G K M Q, .k5 F G K Q R, .k5 F G K R S, .k5 F G L M Q, .k5 F G L O Q, .k5 F G L O R,
  .k5 F G M O Q, .k5 F G M Q T, .k5 F G M R S, .k5 F G Q R S, .k5 F I L M Q, .k5 F I L O R, .k5 F I O R T, .k5 F J K R S
]
private def spT32 : List (OrigSpec) := [
  .k5 F J L M Q, .k5 F J L O Q, .k5 F J L O R, .k5 F J M O Q, .k5 F J M Q T, .k5 F K L M Q, .k5 F K L O Q, .k5 F K M O Q,
  .k5 F K M Q R, .k5 F K M Q T, .k5 F K M R S, .k5 F K Q R S, .k5 F L M Q T, .k5 F L O R T, .k5 F L R S T, .k5 F Q R S T,
  .k5 G I J M R, .k5 G I J O R, .k5 G I K M Q, .k5 G I K O Q, .k5 G I L M Q, .k5 G I L O R, .k5 G J K M Q, .k5 G J K O Q,
  .k5 G J K R S, .k5 G J L M Q, .k5 G J L M R, .k5 G J L O Q, .k5 G J L O R, .k5 G J M O Q, .k5 G J M R S, .k5 G J Q R S
]
private def spT33 : List (OrigSpec) := [
  .k5 G J R S T, .k5 G K L M Q, .k5 G K L M R, .k5 G K L O Q, .k5 G K L O R, .k5 G K L R T, .k5 G K M O Q, .k5 G K M Q T,
  .k5 G K M R S, .k5 G K Q R S, .k5 G K R S T, .k5 G L M O Q, .k5 G L M R S, .k5 G L O R T, .k5 G L R S T, .k5 G M Q R S,
  .k5 G Q R S T, .k5 J L O R T, .k5 J L R S T, .k5 J M O Q R, .k5 J M O S T, .k5 J Q R S T, .k5 K L M O Q, .k5 K L M O S,
  .k5 K L M O T, .k5 K L M Q R, .k5 K L M Q T, .k5 K L M R S, .k5 K L O Q T, .k5 K L O R T, .k5 K L O S T, .k5 K L Q R S
]
private def spT34 : List (OrigSpec) := [
  .k5 K L R S T, .k5 K M O R T, .k5 K M O S T, .k5 K M Q R S, .k5 K M Q S T, .k5 K M R S T, .k5 K Q R S T, .k5 L Q R S T,
  .k5 M O Q R S, .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F O, .k6 A B D E F S, .k6 A B D E G I, .k6 A B D E G J, .k6 A B D E G S,
  .k6 A B D E I L, .k6 A B D E I O, .k6 A B D E I R, .k6 A B D E I S, .k6 A B D E I T, .k6 A B D E J L, .k6 A B D E L O, .k6 A B D E R S,
  .k6 A B D E S T, .k6 A B D F G I, .k6 A B D F G J, .k6 A B D F G S, .k6 A B D F I R, .k6 A B D F I S, .k6 A B D F I T, .k6 A B D F J L
]
private def spT35 : List (OrigSpec) := [
  .k6 A B D F L M, .k6 A B D F L O, .k6 A B D F M O, .k6 A B D F O R, .k6 A B D F S T, .k6 A B D G I O, .k6 A B D G I R, .k6 A B D G I S,
  .k6 A B D G I T, .k6 A B D G K L, .k6 A B D G L O, .k6 A B D G R S, .k6 A B D G S T, .k6 A B D I O R, .k6 A B D I R S, .k6 A B D I S T,
  .k6 A B D J L O, .k6 A B D L M O, .k6 A B D L R S, .k6 A B D O R S, .k6 A B D O S T, .k6 A B E F G I, .k6 A B E F I S, .k6 A B E F I T,
  .k6 A B E F S T, .k6 A B E G I T, .k6 A B E G S T, .k6 A B E I O R, .k6 A B E I R S, .k6 A B E I S T, .k6 A B E L M O, .k6 A B E L R S
]
private def spT36 : List (OrigSpec) := [
  .k6 A B E O R S, .k6 A B E O S T, .k6 A B F G I S, .k6 A B F G S T, .k6 A B F I R S, .k6 A B F I S T, .k6 A B F L M O, .k6 A B F L R S,
  .k6 A B F O R S, .k6 A B F O S T, .k6 A B G I R S, .k6 A B G I S T, .k6 A B G O R S, .k6 A B G O S T, .k6 A B I L M O, .k6 A B I L R S,
  .k6 A B I O R S, .k6 A B I R S T, .k6 A D E F G I, .k6 A D E F I R, .k6 A D E F I S, .k6 A D E F I T, .k6 A D E G I S, .k6 A D E G I T,
  .k6 A D E G S T, .k6 A D E I R S, .k6 A D E O R S, .k6 A D E O S T, .k6 A D F I L O, .k6 A D F I O R, .k6 A D F L M O, .k6 A D F O R S
]
private def spT37 : List (OrigSpec) := [
  .k6 A D G I O R, .k6 A D G I R S, .k6 A D G O R S, .k6 A D I J K L, .k6 A D I L M O, .k6 A D I L R S, .k6 A D I O R S, .k6 A D I R S T,
  .k6 A D L M Q R, .k6 A E F I R S, .k6 A E F L M O, .k6 A E F L R S, .k6 A E G I R S, .k6 A E G J L O, .k6 A E G O R S, .k6 A E I L R S,
  .k6 A E I O R S, .k6 A E J L R S, .k6 A F G J L O, .k6 A F I L R S, .k6 A F I O R S, .k6 A F I R S T, .k6 A F L M Q R, .k6 A G I L R S,
  .k6 A G I O R S, .k6 A G J L R S, .k6 A G L M Q R, .k6 A I J K M O, .k6 A I J K Q R, .k6 A I J L M O, .k6 A I J L R S, .k6 A I L M Q R
]
private def spT38 : List (OrigSpec) := [
  .k6 A I L M R S, .k6 A I M R S T, .k6 A I O R S T, .k6 A L M R S T, .k6 B D E F G I, .k6 B D E F G J, .k6 B D E F G S, .k6 B D E F I S,
  .k6 B D E F I T, .k6 B D E F L O, .k6 B D E F O S, .k6 B D E F R S, .k6 B D E F S T, .k6 B D E G I S, .k6 B D E G I T, .k6 B D E G L O,
  .k6 B D E G O S, .k6 B D E G S T, .k6 B D E I O R, .k6 B D E I R S, .k6 B D E J L O, .k6 B D E K M O, .k6 B D E L M O, .k6 B D E L R S,
  .k6 B D E O S T, .k6 B D F G I S, .k6 B D F G I T, .k6 B D F I J K, .k6 B D F I O R, .k6 B D F I R S, .k6 B D F J L O, .k6 B D F J M O
]
private def spT39 : List (OrigSpec) := [
  .k6 B D F L M O, .k6 B D F L R S, .k6 B D G I O R, .k6 B D G I S T, .k6 B D G J L O, .k6 B D G J M O, .k6 B D G J Q R, .k6 B D G J R S,
  .k6 B D G L M O, .k6 B D I J K L, .k6 B D I L M O, .k6 B D I L R S, .k6 B D I O R S, .k6 B D I R S T, .k6 B D J L M O, .k6 B D J L O S,
  .k6 B D J L R S, .k6 B D J O R S, .k6 B D L M Q R, .k6 B D O R S T, .k6 B E F G J L, .k6 B E F I L R, .k6 B E F I O R, .k6 B E F I R S,
  .k6 B E F J L O, .k6 B E F L M O, .k6 B E F O R S, .k6 B E G J L O, .k6 B E G J M O, .k6 B E G J R S, .k6 B E I L R S, .k6 B E I O R S
]
private def spT40 : List (OrigSpec) := [
  .k6 B E I R S T, .k6 B E J L M O, .k6 B E J L R S, .k6 B E L M R S, .k6 B F G J R S, .k6 B F I J K L, .k6 B F I L R S, .k6 B F I O R S,
  .k6 B F I R S T, .k6 B F J L R S, .k6 B G I O R S, .k6 B G I R S T, .k6 B G J L M O, .k6 B G J L R S, .k6 B G L M Q R, .k6 B G O R S T,
  .k6 B I J K L O, .k6 B I J K M O, .k6 B I J K Q R, .k6 B I J L M O, .k6 B I L M Q R, .k6 B I L M R S, .k6 B I O R S T, .k6 D E F G I T,
  .k6 D E F G J R, .k6 D E F I J K, .k6 D E F I R S, .k6 D E F J L O, .k6 D E F J R S, .k6 D E F L M O, .k6 D E G J L O, .k6 D E G J M O
]
private def spT41 : List (OrigSpec) := [
  .k6 D E G J R S, .k6 D E I J K L, .k6 D E I L M O, .k6 D E I L R S, .k6 D E I O R S, .k6 D E I R S T, .k6 D E J K Q R, .k6 D E J L M O,
  .k6 D E J L R S, .k6 D E J O R S, .k6 D E L M Q R, .k6 D E M R S T, .k6 D F G J M O, .k6 D F G J Q R, .k6 D F G J R S, .k6 D F G L M O,
  .k6 D F I J K L, .k6 D F I L R S, .k6 D F I O R S, .k6 D F I R S T, .k6 D F J L M O, .k6 D F J L O T, .k6 D F J L R S, .k6 D F J O R S,
  .k6 D F L M R S, .k6 D G I L R S, .k6 D G I O R S, .k6 D G I R S T, .k6 D G J L M O, .k6 D G J L R S, .k6 D G J O R S, .k6 D G O R S T
]
private def spT42 : List (OrigSpec) := [
  .k6 D I J K L O, .k6 D I J K L R, .k6 D I J K M O, .k6 D I J K M R, .k6 D I J K Q R, .k6 D I J L M O, .k6 D I J L O S, .k6 D I J L R S,
  .k6 D I L M O S, .k6 D I L M Q R, .k6 D I L M R S, .k6 D I O R S T, .k6 D J K O S T, .k6 D J O R S T, .k6 D L M R S T, .k6 E F G J M O,
  .k6 E F G J R S, .k6 E F G L M O, .k6 E F I L M O, .k6 E F I L R S, .k6 E F I O R S, .k6 E F I R S T, .k6 E F J L M Q, .k6 E F J L R S,
  .k6 E F J O R S, .k6 E F L M Q R, .k6 E F L M R S, .k6 E G I O R S, .k6 E G I R S T, .k6 E G J L M O, .k6 E G J L O S, .k6 E G J L R S
]
private def spT43 : List (OrigSpec) := [
  .k6 E G L M Q R, .k6 E I J K L O, .k6 E I J K L R, .k6 E I J K M O, .k6 E I J K Q R, .k6 E I J L M O, .k6 E I J L O S, .k6 E I J L R S,
  .k6 E I L M Q R, .k6 E I L M R S, .k6 E I L R S T, .k6 E I O R S T, .k6 E J O R S T, .k6 F G I O R S, .k6 F G J L M O, .k6 F G J L O S,
  .k6 F G J L R S, .k6 F I J K L O, .k6 F I J K L R, .k6 F I J K M O, .k6 F I J K Q R, .k6 F I J L M O, .k6 F I L M O S, .k6 F I L M Q R,
  .k6 F I L M R S, .k6 F I L R S T, .k6 F I O R S T, .k6 F J K R S T, .k6 F J L M Q R, .k6 F J O R S T, .k6 F L M R S T, .k6 G I L M Q R
]
private def spT44 : List (OrigSpec) := [
  .k6 G I O R S T, .k6 G J L M Q R, .k6 G J O R S T, .k6 I J K L O S, .k6 I J K L O T, .k6 I J K L R S, .k6 I J K O R S, .k6 I J K O S T,
  .k6 I J K Q R T, .k6 I J K R S T, .k6 I J L M O R, .k6 I J L M O T, .k6 I J L M Q R, .k6 I J L M Q T, .k6 I J L M R S, .k6 I J L R S T,
  .k6 I J M O R S, .k6 I J M O S T, .k6 I J M R S T, .k6 I J O R S T, .k6 I L M O R S, .k6 I L M O S T, .k6 I L M R S T, .k6 J M O R S T,
  .k6 L M O R S T, .j44 A G B D E F, .j44 A G B E D F, .j44 A G B F D E, .j44 A G D E B F, .j44 A G D F B E, .j44 A G E F B D, .j35 A G B D E F
]
private def spT45 : List (OrigSpec) := [
  .j35 A G D B E F, .j35 A G E B D F, .j35 A G F B D E, .j44 A I B D E F, .j44 A I B D E G, .j44 A I B E D F, .j44 A I B E D G, .j44 A I B F D E,
  .j44 A I D E B F, .j44 A I D F B E, .j44 A I E F B D, .j35 A I B D E F, .j35 A I B D E G, .j35 A I B D F G, .j35 A I B E F G, .j35 A I D B D F,
  .j35 A I D B E F, .j35 A I D B E G, .j35 A I D E F G, .j35 A I E B D F, .j35 A I E B D G, .j35 A I E D F G, .j35 A I F B D E, .j35 A I F B D G,
  .j35 A I F D E G, .j35 A I G B D E, .j35 A I G B D F, .j44 A J B D E F, .j44 A J B D E G, .j44 A J B D F G, .j44 A J B E D F, .j44 A J B F D E
]
private def spT46 : List (OrigSpec) := [
  .j44 A J B I D E, .j44 A J B I D F, .j44 A J B I D G, .j44 A J B I E F, .j44 A J B I E G, .j44 A J B I F G, .j44 A J D E B F, .j44 A J D F B E,
  .j44 A J D F E G, .j44 A J D I B E, .j44 A J D I B F, .j44 A J D I B G, .j44 A J D I E F, .j44 A J D I E G, .j44 A J D I F G, .j44 A J E F B D,
  .j44 A J E I B D, .j44 A J E I B F, .j44 A J E I B G, .j44 A J E I D G, .j44 A J E I F G, .j44 A J F I B D, .j44 A J F I B G, .j44 A J F I D E,
  .j44 A J F I D G, .j44 A J F I E G, .j44 A J G I B D, .j44 A J G I B F, .j44 A J G I D E, .j44 A J G I D F, .j35 A J D B E F, .j35 A J D D E G
]
private def spT47 : List (OrigSpec) := [
  .j35 A J E B D F, .j35 A J E B D G, .j35 A J F D E G, .j35 A J G B D F, .j35 A J I B D E, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I B E F,
  .j35 A J I B E G, .j35 A J I B F G, .j35 A J I D E F, .j35 A J I D E G, .j35 A J I D F G, .j35 A J I E F G, .j44 A K B D E G, .j44 A K B D F G,
  .j44 A K B J D E, .j44 A K D J B E, .j44 A K D J F G, .j44 A K E G B D, .j44 A K E J B D, .j44 A K F J B D, .j44 A K F J D E, .j44 A K G J B D,
  .j44 A K G J D E, .j44 A L B D E F, .j44 A L B D E G, .j44 A L B D E J, .j44 A L B D F G, .j44 A L B D G J, .j44 A L B E D F, .j44 A L B E D G
]
private def spT48 : List (OrigSpec) := [
  .j44 A L B E G J, .j44 A L B F D E, .j44 A L B F G J, .j44 A L B G D E, .j44 A L B I D E, .j44 A L B I D F, .j44 A L B I D G, .j44 A L B I G J,
  .j44 A L B I G K, .j44 A L D E B F, .j44 A L D E B G, .j44 A L D E G J, .j44 A L D F B E, .j44 A L D F G J, .j44 A L D G B E, .j44 A L D G E F,
  .j44 A L D I E G, .j44 A L D I G J, .j44 A L E F B D, .j44 A L E F G J, .j44 A L E G B D, .j44 A L E I D F, .j44 A L E I G J, .j44 A L F G B D,
  .j44 A L F I B D, .j44 A L F I G J, .j44 A L G I B D, .j35 A L E B D G, .j35 A L F B D G, .j35 A L I B D E, .j35 A L I B D F, .j35 A L I B D G
]
private def spT49 : List (OrigSpec) := [
  .j35 A L I B D J, .j35 A L I B D K, .j35 A L I B E F, .j35 A L I B E G, .j35 A L I D E J, .j35 A L I D F G, .j35 A L I D G J, .j35 A L I E F G,
  .j35 A L I E F J, .j35 A L I E G J, .j35 A L I E G K, .j35 A L I F G J, .j35 A L I F G K, .j35 A M I B D E, .j35 A M I B D F, .j35 A M L I J K,
  .j44 A O E I J L, .j35 A O I B D E, .j35 A O I B D F, .j35 A O I B D G, .j35 A O I B D J, .j35 A O I B D L, .j35 A O I B D M, .j35 A O I B E F,
  .j35 A O I B E G, .j35 A O I B E J, .j35 A O I B E L, .j35 A O I B F J, .j35 A O I B F L, .j35 A O I B G J, .j35 A O I B G L, .j35 A O I B J L
]
private def spT50 : List (OrigSpec) := [
  .j35 A O I D E F, .j35 A O I D E G, .j35 A O I D E J, .j35 A O I D E L, .j35 A O I D F J, .j35 A O I D F L, .j35 A O I D G J, .j35 A O I D G L,
  .j35 A O I D G M, .j35 A O I D J L, .j35 A O I D J M, .j35 A O I E F J, .j35 A O I E F L, .j35 A O I E F M, .j35 A O I E G J, .j35 A O I E G M,
  .j35 A O I E J L, .j35 A O I E J M, .j35 A O I E L M, .j35 A O I F G J, .j35 A O I F J L, .j35 A O I F L M, .j35 A O I G J L, .j35 A O I I J K,
  .j35 A O I I J L, .j44 A S E I D E, .j44 B I D E F G, .j44 B I D F E G, .j44 B I E F D G, .j35 B I D E F G, .j35 B I E D F G, .j35 B I F D E G
]
private def spT51 : List (OrigSpec) := [
  .j35 B I G D E F, .j44 B J D E F G, .j44 B J D F E G, .j44 B J D I E F, .j44 B J D I E G, .j44 B J D I F G, .j44 B J E F D G, .j44 B J E I D F,
  .j44 B J E I D G, .j44 B J E I F G, .j44 B J F I D E, .j44 B J F I D G, .j44 B J F I E G, .j44 B J G I D E, .j44 B J G I D F, .j44 B J G I E F,
  .j35 B J D D E F, .j35 B J E D F G, .j35 B J G D E F, .j35 B J I D E F, .j35 B J I D E G, .j35 B J I D F G, .j35 B J I E F G, .j44 B K D E F G,
  .j44 B K D F E G, .j44 B K D J E F, .j44 B K E F D G, .j44 B K E F I J, .j44 B K E J D F, .j44 B K E J D G, .j44 B K F J D G, .j44 B K G J D E
]
private def spT52 : List (OrigSpec) := [
  .j44 B K G J D F, .j44 B K G J E G, .j44 B L D E F G, .j44 B L D E G J, .j44 B L D E G K, .j44 B L D F E G, .j44 B L D F E K, .j44 B L D F G J,
  .j44 B L D F G K, .j44 B L D G E F, .j44 B L D G F K, .j44 B L D I E J, .j44 B L D I F J, .j44 B L D I G J, .j44 B L D I G K, .j44 B L D J E F,
  .j44 B L D J E G, .j44 B L D J E K, .j44 B L D J F G, .j44 B L D J F K, .j44 B L D J G K, .j44 B L E F D G, .j44 B L E F D J, .j44 B L E F D K,
  .j44 B L E F G J, .j44 B L E G D F, .j44 B L E G D K, .j44 B L E I D J, .j44 B L E I G J, .j44 B L E J D F, .j44 B L E J D G, .j44 B L E J F K
]
private def spT53 : List (OrigSpec) := [
  .j44 B L E J G K, .j44 B L F G D E, .j44 B L F G D K, .j44 B L F G E K, .j44 B L F I D E, .j44 B L F I D J, .j44 B L F I G J, .j44 B L F J D E,
  .j44 B L F J D G, .j44 B L G I D E, .j44 B L G I D J, .j44 B L G I D K, .j44 B L G J D E, .j44 B L G J D F, .j35 B L D E F J, .j35 B L D E F K,
  .j35 B L D E G J, .j35 B L E D G J, .j35 B L F D E G, .j35 B L F D G J, .j35 B L F D J K, .j35 B L F E G J, .j35 B L G D E F, .j35 B L I D E F,
  .j35 B L I D E J, .j35 B L I D E K, .j35 B L I D F G, .j35 B L I D F J, .j35 B L I D F K, .j35 B L I D G J, .j35 B L I D G K, .j35 B L I E F J
]
private def spT54 : List (OrigSpec) := [
  .j35 B L I E G J, .j35 B L I F G J, .j35 B L I F G K, .j44 B M D L E G, .j44 B M D L E J, .j44 B M D L F J, .j44 B M E J D F, .j44 B M E J D G,
  .j44 B M E L D G, .j44 B M E L D J, .j44 B M E L J K, .j44 B M F L D E, .j44 B M F L D G, .j44 B M F L D J, .j44 B M F L E J, .j44 B M G L D E,
  .j44 B M G L D F, .j44 B M G L D J, .j44 B M I L D J, .j44 B M J L D F, .j35 B M I D F K, .j44 B O D I E L, .j44 B O D I F L, .j44 B O D I G L,
  .j44 B O D J D L, .j44 B O E I D L, .j44 B O E I F L, .j44 B O E I J L, .j44 B O E J K L, .j44 B O F I D L, .j35 B O D E J L, .j35 B O D E K L
]
private def spT55 : List (OrigSpec) := [
  .j35 B O D E L M, .j35 B O D F L M, .j35 B O D G J L, .j35 B O D I L M, .j35 B O D J L M, .j35 B O E D F L, .j35 B O E D G L, .j35 B O E D G M,
  .j35 B O E D J L, .j35 B O E D K M, .j35 B O E D L M, .j35 B O F D J L, .j35 B O F D L M, .j35 B O F E J L, .j35 B O F G J L, .j35 B O F G L M,
  .j35 B O F I L M, .j35 B O G D J L, .j35 B O G D J M, .j35 B O G J L M, .j35 B O I D E F, .j35 B O I D E J, .j35 B O I D E K, .j35 B O I D E L,
  .j35 B O I D E M, .j35 B O I D F G, .j35 B O I D F J, .j35 B O I D F K, .j35 B O I D F L, .j35 B O I D F M, .j35 B O I D G J, .j35 B O I D G L
]
private def spT56 : List (OrigSpec) := [
  .j35 B O I D G M, .j35 B O I D J K, .j35 B O I D J L, .j35 B O I D J M, .j35 B O I D K L, .j35 B O I D K M, .j35 B O I D L M, .j35 B O I E F J,
  .j35 B O I E F L, .j35 B O I E G J, .j35 B O I E G L, .j35 B O I E J L, .j35 B O I E J M, .j35 B O I E L M, .j35 B O I F G J, .j35 B O I F G L,
  .j35 B O I F J L, .j35 B O I F J M, .j35 B O I F L M, .j35 B O I G J L, .j35 B O I G J M, .j35 B O I G L M, .j35 B O I I J K, .j35 B O I I J L,
  .j35 B O I I J M, .j35 B O I J K M, .j35 B O I J L M, .j35 B R I F J Q, .j44 B T G I I S, .j44 D J E I F G, .j44 D J F I E G, .j44 D J G I E F
]
private def spT57 : List (OrigSpec) := [
  .j35 D J I E F G, .j44 D K E J F G, .j44 D K F J E G, .j44 D K G I I J, .j44 D K G J E F, .j44 D K G J E G, .j44 D K G J F G, .j44 D L E F G J,
  .j44 D L E F G K, .j44 D L E F J K, .j44 D L E G F K, .j44 D L E I F J, .j44 D L E I G J, .j44 D L E I G K, .j44 D L E J F G, .j44 D L E J F K,
  .j44 D L E J G K, .j44 D L F G E J, .j44 D L F G E K, .j44 D L F I E J, .j44 D L F I E K, .j44 D L F I G J, .j44 D L F J E G, .j44 D L F J E K,
  .j44 D L F J G K, .j44 D L G I E J, .j44 D L G I F K, .j44 D L G J E F, .j44 D L G J E K, .j44 D L G J F K, .j35 D L E F G J, .j35 D L E I J K
]
private def spT58 : List (OrigSpec) := [
  .j35 D L F E G J, .j35 D L F E G K, .j35 D L F E J K, .j35 D L F I J K, .j35 D L G E F J, .j35 D L I E F J, .j35 D L I E F K, .j35 D L I E G J,
  .j35 D L I E G K, .j35 D L I E I K, .j35 D L I F G J, .j35 D L I F G K, .j35 D L I F J K, .j35 D L I I J K, .j35 D L J E F G, .j35 D L J E G K,
  .j35 D L J F G K, .j35 D L J I J K, .j44 D M E L F G, .j44 D M E L F J, .j44 D M E L F K, .j44 D M E L G J, .j44 D M E L G K, .j44 D M E L J K,
  .j44 D M F I E K, .j44 D M F L E G, .j44 D M F L E J, .j44 D M F L E K, .j44 D M F L G K, .j44 D M F L J K, .j44 D M G I E K, .j44 D M G J F K
]
private def spT59 : List (OrigSpec) := [
  .j44 D M G L E F, .j44 D M G L E J, .j44 D M G L E K, .j44 D M G L F J, .j44 D M G L F K, .j44 D M I L E J, .j44 D M I L E K, .j44 D M I L F G,
  .j44 D M I L F K, .j44 D M I L G K, .j44 D M I L J K, .j44 D M J L E F, .j44 D M J L E G, .j44 D M J L E K, .j44 D M J L F G, .j44 D M J L F K,
  .j44 D M J L G K, .j35 D M I E G K, .j35 D M I F G K, .j35 D M L I J K, .j44 D O E F G L, .j44 D O E I F L, .j44 D O E I G J, .j44 D O E I G L,
  .j44 D O E I J K, .j44 D O E I J L, .j44 D O E I J M, .j44 D O E I K L, .j44 D O E I K M, .j44 D O E I L M, .j44 D O E J F L, .j44 D O E J G L
]
private def spT60 : List (OrigSpec) := [
  .j44 D O E J L M, .j44 D O F I E L, .j44 D O F I G L, .j44 D O F I J L, .j44 D O F I K M, .j44 D O F I L M, .j44 D O F J L M, .j44 D O G I F L,
  .j44 D O G I J L, .j44 D O G I K M, .j44 D O G I L M, .j44 D O G J L M, .j35 D O E F J L, .j35 D O E F J M, .j35 D O E G J L, .j35 D O E G J M,
  .j35 D O E I J K, .j35 D O E I L M, .j35 D O E J K M, .j35 D O E J L M, .j35 D O F E F J, .j35 D O F E G L, .j35 D O F E I L, .j35 D O F E J L,
  .j35 D O F E L M, .j35 D O F G J L, .j35 D O F G J M, .j35 D O F G L M, .j35 D O F I J L, .j35 D O F J K M, .j35 D O F J L M, .j35 D O G E F J
]
private def spT61 : List (OrigSpec) := [
  .j35 D O G E J L, .j35 D O G E K L, .j35 D O G E L M, .j35 D O G F J L, .j35 D O G F J M, .j35 D O G F L M, .j35 D O G J K M, .j35 D O I E F G,
  .j35 D O I E F I, .j35 D O I E F J, .j35 D O I E F K, .j35 D O I E F L, .j35 D O I E G J, .j35 D O I E G L, .j35 D O I E I L, .j35 D O I E J K,
  .j35 D O I E J L, .j35 D O I E K L, .j35 D O I E K M, .j35 D O I E L M, .j35 D O I F G J, .j35 D O I F G L, .j35 D O I F G M, .j35 D O I F J K,
  .j35 D O I F J L, .j35 D O I F J M, .j35 D O I F K L, .j35 D O I F K M, .j35 D O I F L M, .j35 D O I G J L, .j35 D O I G J M, .j35 D O I G K L
]
private def spT62 : List (OrigSpec) := [
  .j35 D O I G K M, .j35 D O I G L M, .j35 D O I I J L, .j35 D O I J K L, .j35 D O I J K M, .j35 D O I J L M, .j44 D Q E J G K, .j44 D Q E L F G,
  .j44 D Q E L F K, .j44 D Q F J J K, .j44 D Q F J L M, .j44 D Q F M G J, .j44 D Q G K F G, .j44 D Q G L F K, .j44 D Q G M F K, .j44 D Q J M E K,
  .j44 D Q J M F K, .j44 D Q J M G K, .j44 D Q J O E G, .j44 D Q J O F K, .j44 D Q L M E K, .j44 D Q L M F G, .j44 D Q L M F K, .j44 D Q L M G J,
  .j44 D Q L M J K, .j44 D Q L O G J, .j44 D Q M O E K, .j44 D R E M F Q, .j44 D R E M J K, .j44 D R E O F Q, .j44 D R E O G J, .j44 D R E O G M
]
private def spT63 : List (OrigSpec) := [
  .j44 D R E O J K, .j44 D R E O J M, .j44 D R E O K M, .j44 D R E O L M, .j44 D R F G K Q, .j44 D R F J E Q, .j44 D R F J K Q, .j44 D R F L G M,
  .j44 D R F L G Q, .j44 D R F M G J, .j44 D R F M J K, .j44 D R F O E J, .j44 D R F O E Q, .j44 D R F O G J, .j44 D R F O J K, .j44 D R F O J L,
  .j44 D R F O J M, .j44 D R F O K M, .j44 D R F O L M, .j44 D R G I F Q, .j44 D R G J K Q, .j44 D R G L E Q, .j44 D R G L F M, .j44 D R G L F Q,
  .j44 D R G O F J, .j44 D R G O F M, .j44 D R G O J L, .j44 D R G O K M, .j44 D R J L E Q, .j44 D R J L F Q, .j44 D R J L G Q, .j44 D R J O E J
]
private def spT64 : List (OrigSpec) := [
  .j44 D R J O F G, .j44 D R J O F K, .j44 D R J O F M, .j44 D R J O G J, .j44 D R J O G K, .j44 D R J O G M, .j44 D R J O K M, .j44 D R K L E Q,
  .j44 D R K L F Q, .j44 D R K M G Q, .j44 D R L M E Q, .j44 D R L M F Q, .j44 D R L M G Q, .j44 D R L O E Q, .j44 D R L O F Q, .j44 D R L O I O,
  .j44 D R L O K Q, .j35 D R E I O Q, .j35 D R E J O Q, .j35 D R G I O Q, .j35 D R G L M Q, .j35 D R I E F G, .j35 D R I E F Q, .j35 D R I E G Q,
  .j35 D R I E J Q, .j35 D R I J M Q, .j35 D R I L M Q, .j35 D S E F I R, .j35 D S E F L O, .j35 D S E G J R, .j35 D S E I O R, .j35 D S E J L R
]
private def spT65 : List (OrigSpec) := [
  .j35 D S F G J R, .j35 D S F I O R, .j35 D S F J L R, .j35 D S G E G R, .j35 D S G F J R, .j35 D S G I O R, .j35 D S G J L R, .j35 D S I F G R,
  .j35 D S I F J R, .j35 D S I F L R, .j35 D S I G J R, .j35 D S I G L R, .j35 D S O I L R, .j35 D S O I O R, .j44 D T F I E F, .j44 E K G J F G,
  .j44 E L F G G K, .j44 E L F I G J, .j44 E L F I G K, .j44 E L F J G K, .j44 E L F J J K, .j44 E L G I F J, .j44 E L G J F K, .j35 E L F I J K,
  .j35 E L I F G J, .j35 E L I F G K, .j35 E L I F J K, .j35 E L I I J K, .j35 E L J F G K, .j35 E L J I J K, .j44 E M F L G J, .j44 E M F L G K
]
private def spT66 : List (OrigSpec) := [
  .j44 E M F L J K, .j44 E M G L F J, .j44 E M G L F K, .j44 E M I L F G, .j44 E M I L F J, .j44 E M I L F K, .j44 E M I L G K, .j44 E M I L J K,
  .j44 E M J L F G, .j44 E M J L F K, .j44 E M J L G K, .j44 E M J L I K, .j35 E M I F G K, .j35 E M L I J K, .j44 E O F I G L, .j44 E O F I J L,
  .j44 E O F I J M, .j44 E O F I K L, .j44 E O F I K M, .j44 E O F I L M, .j44 E O F J G L, .j44 E O F J L M, .j44 E O G I F L, .j44 E O G I F M,
  .j44 E O G I J L, .j44 E O G I K L, .j44 E O G I K M, .j44 E O G I L M, .j44 E O G J K M, .j44 E O G J L M, .j35 E O F G J L, .j35 E O F G J M
]
private def spT67 : List (OrigSpec) := [
  .j35 E O F G K M, .j35 E O F G L M, .j35 E O F I L M, .j35 E O F J K M, .j35 E O F J L M, .j35 E O G F J L, .j35 E O G F J M, .j35 E O G F K L,
  .j35 E O G J L M, .j35 E O I F G J, .j35 E O I F G K, .j35 E O I F G L, .j35 E O I F G M, .j35 E O I F I L, .j35 E O I F J K, .j35 E O I F J L,
  .j35 E O I F J M, .j35 E O I F K L, .j35 E O I F K M, .j35 E O I F L M, .j35 E O I G J L, .j35 E O I G J M, .j35 E O I G K L, .j35 E O I G K M,
  .j35 E O I G L M, .j35 E O I I J K, .j35 E O I I J L, .j35 E O I J K L, .j35 E O I J K M, .j35 E O I J L M, .j35 E O J F G M, .j35 E O J G J L
]
private def spT68 : List (OrigSpec) := [
  .j44 E Q F M G K, .j44 E Q F O G J, .j44 E Q F O G K, .j44 E Q G J F K, .j44 E Q G J J K, .j44 E Q G L F K, .j44 E Q G M F K, .j44 E Q G O F K,
  .j44 E Q J K F J, .j44 E Q J L G K, .j44 E Q J O F G, .j44 E Q L M F K, .j44 E Q L M G K, .j44 E Q L O F K, .j44 E Q L O G K, .j44 E R F G K Q,
  .j44 E R F J K Q, .j44 E R F J L Q, .j44 E R F L G M, .j44 E R F L G Q, .j44 E R F M J Q, .j44 E R F O G J, .j44 E R F O G K, .j44 E R F O J K,
  .j44 E R F O J L, .j44 E R F O J M, .j44 E R F O J Q, .j44 E R F O K M, .j44 E R F O L M, .j44 E R G I F Q, .j44 E R G J K Q, .j44 E R G L F Q
]
private def spT69 : List (OrigSpec) := [
  .j44 E R G O F J, .j44 E R G O F M, .j44 E R G O J M, .j44 E R G O K M, .j44 E R G O K Q, .j44 E R G O L M, .j44 E R J L F Q, .j44 E R J L G Q,
  .j44 E R J M F K, .j44 E R J M G K, .j44 E R J O F G, .j44 E R J O F J, .j44 E R J O F K, .j44 E R J O F L, .j44 E R J O F M, .j44 E R J O G K,
  .j44 E R J O G M, .j44 E R J O G Q, .j44 E R J O K M, .j44 E R J O K Q, .j44 E R J O L M, .j44 E R J O L Q, .j44 E R K L F Q, .j44 E R K L G Q,
  .j44 E R K M G Q, .j44 E R L M F Q, .j44 E R L M G Q, .j44 E R L M I L, .j44 E R L M I O, .j44 E R L O F J, .j44 E R L O G J, .j44 E R L O G Q
]
private def spT70 : List (OrigSpec) := [
  .j44 E R L O I L, .j44 E R L O J K, .j44 E R L O J M, .j44 E R L O J Q, .j44 E R L O K Q, .j44 E R L O M Q, .j35 E R F G K Q, .j35 E R G F K Q,
  .j35 E R I F K M, .j35 E R I F K Q, .j35 E R I F L Q, .j35 E R I G K Q, .j35 E R I L M Q, .j35 E R O G K Q, .j35 E S F G J R, .j35 E S F I L R,
  .j35 E S F I O R, .j35 E S F J L R, .j35 E S G I O R, .j35 E S G J L R, .j35 E S I F G R, .j35 E S I F J R, .j35 E S I F L R, .j35 E S I F O R,
  .j35 E S I G J R, .j35 E S I G L R, .j35 E S I J L R, .j35 E S I J O R, .j35 E S I L M R, .j35 E S O I O R, .j35 E S R I O R, .j35 E T F I O R
]
private def spT71 : List (OrigSpec) := [
  .j35 E T I J L O, .j35 E T I J M O, .j35 E T I L M O, .j35 E T I M R S, .j35 E T I O R S, .j35 E T S I O Q, .j35 E T S I O R, .j35 E T S J L R,
  .j44 F K G I I J, .j35 F L I I J K, .j35 F L J I J K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j44 F M J L G K, .j35 F M L I J K,
  .j44 F O G I J L, .j44 F O G I J M, .j44 F O G I K L, .j44 F O G I K M, .j44 F O G I L M, .j44 F O G J L M, .j44 F O I L J L, .j35 F O G J L M,
  .j35 F O I G J L, .j35 F O I G J M, .j35 F O I G K L, .j35 F O I G K M, .j35 F O I G L M, .j35 F O I I J L, .j35 F O I J K L, .j35 F O I J K M
]
private def spT72 : List (OrigSpec) := [
  .j35 F O I J L M, .j35 F O L I J L, .j44 F Q G J J K, .j44 F Q G J L M, .j44 F Q I O G K, .j44 F Q J O G K, .j44 F Q L M G J, .j44 F Q L M G K,
  .j44 F Q L M J K, .j44 F Q L O G K, .j44 F Q L O J K, .j44 F R G I K Q, .j44 F R G J K M, .j44 F R G J K Q, .j44 F R G J L Q, .j44 F R G O K M,
  .j44 F R G O L M, .j44 F R G O L Q, .j44 F R G O M Q, .j44 F R J K G Q, .j44 F R J L G Q, .j44 F R J L K Q, .j44 F R J M G K, .j44 F R J O G K,
  .j44 F R J O G M, .j44 F R J O G Q, .j44 F R J O K L, .j44 F R J O K M, .j44 F R J O K Q, .j44 F R J O L M, .j44 F R J O L Q, .j44 F R J O M Q
]
private def spT73 : List (OrigSpec) := [
  .j44 F R K L G Q, .j44 F R K M G Q, .j44 F R K O G Q, .j44 F R L M G Q, .j44 F R L M J Q, .j44 F R L M K Q, .j44 F R L O G J, .j44 F R L O G K,
  .j44 F R L O G Q, .j44 F R L O I O, .j44 F R L O J K, .j44 F R L O J L, .j44 F R L O J Q, .j44 F R L O K M, .j44 F R L O K Q, .j44 F R L O M Q,
  .j35 F R G L M Q, .j35 F R I G J Q, .j35 F R I G K L, .j35 F R I G K Q, .j35 F R I G M Q, .j35 F R I G O Q, .j35 F R I J K Q, .j35 F R I J L Q,
  .j35 F R I J M Q, .j35 F R I J O Q, .j35 F R I L M Q, .j35 F R J G K Q, .j35 F R O J K Q, .j44 F S G O J R, .j35 F S G I O R, .j35 F S G J L R
]
private def spT74 : List (OrigSpec) := [
  .j35 F S I G J R, .j35 F S I G L R, .j35 F S I J L R, .j35 F S I J O R, .j35 F S I L M R, .j35 F S O I O R, .j35 F S R I O R, .j35 F S R L M Q,
  .j44 F T Q R G I, .j35 F T I J L O, .j35 F T I J M O, .j35 F T I J R S, .j35 F T I L M O, .j35 F T I L R S, .j35 F T I M R S, .j35 F T I O R S,
  .j35 F T S I O R, .j35 F T S J L R, .j35 F T S J M Q, .j44 G O I J J L, .j44 G O I J K M, .j44 G O I J L M, .j35 G O I J L M, .j44 G R J K K Q,
  .j44 G R J L K Q, .j44 G R J L M Q, .j44 G R J M K Q, .j44 G R J M L Q, .j44 G R J M M Q, .j44 G R J O K M, .j44 G R J O K Q, .j44 G R J O L Q
]
private def spT75 : List (OrigSpec) := [
  .j44 G R J O M Q, .j44 G R L M K Q, .j44 G R L O K M, .j44 G R L O K Q, .j35 G R I J L Q, .j35 G R I J M Q, .j35 G R I L M Q, .j35 G R O L M Q,
  .j35 G S I J L O, .j35 G S I J L R, .j35 G S I J O R, .j35 G S O I O R, .j35 G S R I O R, .j35 G S R L M Q, .j44 G T M O R S, .j44 G T R S M Q,
  .j35 G T I J L O, .j35 G T I L M O, .j35 G T I L R S, .j35 G T I O R S, .j35 G T S I O R, .j35 G T S J M Q, .j35 G T S J O Q, .j35 G T S L M Q,
  .j35 I O J J L M, .j35 I O L J K M, .j35 I O L J L M, .j44 I Q L M J K, .j44 I Q L O J K, .j44 I Q M O J K, .j44 I R L O J K, .j44 I R L O J Q
]
private def spT76 : List (OrigSpec) := [
  .j44 I R L O O Q, .j35 I R O J K L, .j44 I S M O O R, .j35 I S R J L R, .j44 I T R S J K, .j44 I T R S O R, .j35 I T O J M Q, .j35 I T S J K M,
  .j35 I T S J K Q, .j35 I T S J M Q, .j35 I T S J O R, .j35 I T S L M Q, .j44 J Q M O K L, .j44 J R L O K M, .j44 J R L O K Q, .j44 J R L O M Q,
  .j44 J R L O O Q, .j44 J R M O K Q, .j44 J S L O K R, .j44 J T M O R S, .j44 J T O R M Q, .j44 J T R S K Q, .j44 J T R S M Q, .j44 K T M O R S,
  .j44 L T O R M Q, .j44 L T O S M Q, .j44 L T R S M Q, .j35 L T O M R S
]

private def origSpecsT : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spT0) (.leaf spT1)) (.node (.leaf spT2) (.leaf spT3))) (.node (.node (.leaf spT4) (.leaf spT5)) (.node (.leaf spT6) (.node (.leaf spT7) (.leaf spT8))))) (.node (.node (.node (.leaf spT9) (.leaf spT10)) (.node (.leaf spT11) (.node (.leaf spT12) (.leaf spT13)))) (.node (.node (.leaf spT14) (.leaf spT15)) (.node (.leaf spT16) (.node (.leaf spT17) (.leaf spT18)))))) (.node (.node (.node (.node (.leaf spT19) (.leaf spT20)) (.node (.leaf spT21) (.leaf spT22))) (.node (.node (.leaf spT23) (.leaf spT24)) (.node (.leaf spT25) (.node (.leaf spT26) (.leaf spT27))))) (.node (.node (.node (.leaf spT28) (.leaf spT29)) (.node (.leaf spT30) (.node (.leaf spT31) (.leaf spT32)))) (.node (.node (.leaf spT33) (.leaf spT34)) (.node (.leaf spT35) (.node (.leaf spT36) (.leaf spT37))))))) (.node (.node (.node (.node (.node (.leaf spT38) (.leaf spT39)) (.node (.leaf spT40) (.leaf spT41))) (.node (.node (.leaf spT42) (.leaf spT43)) (.node (.leaf spT44) (.node (.leaf spT45) (.leaf spT46))))) (.node (.node (.node (.leaf spT47) (.leaf spT48)) (.node (.leaf spT49) (.node (.leaf spT50) (.leaf spT51)))) (.node (.node (.leaf spT52) (.leaf spT53)) (.node (.leaf spT54) (.node (.leaf spT55) (.leaf spT56)))))) (.node (.node (.node (.node (.leaf spT57) (.leaf spT58)) (.node (.leaf spT59) (.node (.leaf spT60) (.leaf spT61)))) (.node (.node (.leaf spT62) (.leaf spT63)) (.node (.leaf spT64) (.node (.leaf spT65) (.leaf spT66))))) (.node (.node (.node (.leaf spT67) (.leaf spT68)) (.node (.leaf spT69) (.node (.leaf spT70) (.leaf spT71)))) (.node (.node (.leaf spT72) (.leaf spT73)) (.node (.leaf spT74) (.node (.leaf spT75) (.leaf spT76)))))))

private def rsT0 : List (List Lit × List Cid) := [
  ([P M O S,N F I L,N E I L,N D I L,N B I L,P O S T],[k A A A,k A A E,k A A G,k A A M,k A A O,k F F D,k F D D,k G M B,k D D J,k E O J,k J J I,k K G E,k K T L,k G L R,k E M J,k E S G,k F A T,k I R S,k J J B,k K G A,k D K A,k D S Q,k E F S,k F G I]), ([N E F J,P E F G,N D E F],[k A A M,k B E O,k E F S,k K E O,k B M L]),
  ([P F G K,P E F G,P B D E,P A B D,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B F A,k A A Q,k D D I,k F F D,k F G F,k B M M,k B T J,k A A L,k D G D,k F F T,k G M F,k D I D,k D E D,k F Q S,k G J J,k F B T,k F D E,k D E F,k D E E,k I E R,k D D K,k I I E,k D E G,k B J S,k G L T,k G T A,k B K D,k K F F,k K F G,k E I M,k K G K,k F D J,k F D R,k F D S,k F D T,k I F G,k F E D,k G L K,k G L A,k K K J,k K J S,k E D O,k L M J,k I G Q,k F B I,k I A A,k E B F,k E B G,k J K J,k J S S,k F I A,k K T A]), ([P B D F,N F L M,N F J L,N A I L,P A B D,N A I J],[k A A A,k A A B,k A A F,k A A O,k I D M,k G T B,k D D I,k F F T,k E K F,k E J R,k G L K]),
  ([P L M Q,N G M R,P R S T,P J L O,N E I T,N D E L,P D F G,N D E J,N E I R],[k A A A,k A A B,k A A F,k A A O,k D D I,k F F T,k D G T,k G L K,k K R K,k E I F,k J G S,k K S Q,k F A I,k L M J]), ([P F G J,P E F G,P B D E,P A B D,P R S T],[k A A A,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B E R,k A A Q,k L M M,k F F D,k F G F,k B T J,k A A L,k D F S,k D G D,k F F T,k B E Q,k D I D,k D E D,k F Q S,k G J J,k F F O,k F B T,k F D E,k D E E,k I E R,k K J G,k D D K,k I I E,k K K G,k A F B,k B J S,k G L T,k G T A,k G T F,k I D L,k K F F,k E L A,k L I O,k L I Q,k F D J,k G T D,k E D K,k K J O,k E A Q,k B F D,k K K F,k K J T,k L M O,k D T G,k J D L,k F G S,k F I A,k K T A,k J S O,k L M Q,k F A B,k F A Q,k J E M,k K K L]),
  ([P J L M,N L M Q,P B D E,P A B D,P R S T,N F G J],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k D D I,k F F D,k E J D,k A A L,k D D O,k D F D,k F Q L,k L K F,k L K I,k F Q S,k G J J,k G K Q,k D F B,k G T A,k G L T,k A F B,k I E R,k K K L,k E T Q,k I D L,k J E M,k E I R,k F A B,k K I J,k K K F,k F G L,k E G M,k I G M,k K K B,k I D A,k E T M,k E B I,k G L S,k J K L,k F F J,k F I A,k J S T,k K T A]), ([N L M Q,N F G J,P R S T,P A B D,P B D E,N F J K],[k A A A,k A A E,k A A G,k A A J,k A A M,k L M S,k D G Q,k F F D,k E O A,k E T G,k A A L,k D F G,k E S B,k F A Q,k F G G,k L K K,k F Q S,k G J J,k G K Q,k D F F,k E F S,k A F B,k I E R,k B J S,k B T L,k E T L,k B G A,k I D L,k K F B,k K J T,k E I R,k F G L,k E K F,k I G S,k E G M,k I D M,k B I I,k K K B,k D T Q,k K K F,k J E J,k E L G,k F I A,k I D J,k K S S,k K T A,k E A I,k L L T,k J S M,k E T R]),
  ([P E G J,P J M O,N E I O,N F G J,P G J L],[k A A F,k A A K,k A A O,k K K B,k K K A,k F F T,k E T L,k L L O]), ([N E G I,P E J L,N G I O,P E F J],[k A A F,k A A G,k A A K,k E Q J,k K I F,k F G F,k F A S,k L K Q,k K F B,k B T L]),
  ([P E F G,P A B D,P R S T,P B D E],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k F G G,k L M M,k L M R,k D D I,k F G F,k A A L,k F F T,k L M L,k B M L,k E J D,k E T F,k E T I,k D I D,k F Q S,k G J J,k G K Q,k L M T,k L K M,k I I E,k G L K,k A F B,k B J S,k G T A,k E T J,k I D L,k E I F,k L O B,k F G L,k E G M,k I E G,k K K A,k L O A,k G M R,k F A R,k F A T,k D T Q,k J E J,k J G T,k F G S,k K R K]), ([P E F J,N B D J,N J L O,N K M O,P R S T,P B D E,P A B D,P G J M,P F J M],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k I J Q,k L O D,k F F D,k E S E,k F A S,k F D K,k A A L,k D G D,k F F T,k E F L,k B G A,k D E D,k F Q S,k G J J,k F D E,k D E E,k I E R,k K J T,k K J M,k A F B,k B J S,k I D L,k I E F,k G M M,k E A I,k J E K,k J I B,k F G S,k F I A,k K R K,k K S S,k K T A,k L B E,k L M E,k F E G,k F A O,k L L M,k J S Q,k E A T]),
  ([N L M Q,N B D J,N K M O,P R S T,P F J K,P B D E,P A B D,P G J L,N D E F,N G L M],[k A A G,k A A J,k A A K,k A A M,k E L G,k F E J,k A A L,k D E D,k F Q S,k G J J,k D E E,k I E R,k A F B,k B J S,k I D L,k I D O,k E I R,k E A I,k J E E,k J E K,k K J T,k F I A,k L B F,k K S S,k K T A,k E A T,k L M E,k J S Q,k F D F]), ([N J M O,P A B D,P R S T,P B D E],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O D,k F A T,k F D L,k F E T,k F F D,k L L K,k D I K,k A A L,k D G D,k F F T,k E O A,k D I D,k D F B,k F F O,k D I J,k D E D,k D E J,k F Q S,k G J J,k G K I,k F D E,k E M F,k F A R,k F D J,k D E E,k D E I,k D E O,k G L E,k B M O,k A F B,k B J S,k B Q K,k D G G,k L A K,k I D L,k I D Q,k I E J,k K T J,k L O E,k G M S,k E G M,k K E R,k F G I,k G I B,k E F S,k L O F,k D G S,k L F I,k G M D,k E G E,k D G K,k F D F,k L E I,k I G K,k G M M,k E A I,k J E K,k J I B,k F G S,k K R K]),
  ([N J L O,N E O R,P R S T,P B D E,P A B D,P L M R,N D J K],[k A A F,k A A J,k A A K,k A A M,k A A O,k L O D,k L O G,k E M G,k E S E,k A A L,k F F T,k E O A,k F I B,k D E D,k F Q S,k G K I,k L L O,k D E E,k I E R,k L A G,k E I J,k A F B,k B Q K,k D A S,k K G Q,k I D Q,k D A R,k F G I,k E A T,k E B D,k E F L,k L L M,k J S R,k F E G,k F D M,k D B K,k G M D,k K T K]), ([N B D J,P F G K,N J L M,N E I O,P J L O,N M R S,N D E F,N D E O,N E O R,N F I R,N D J M,N B J K],[k A A F,k A A O,k E B D,k A I T,k F F T,k E B G,k L F F,k J S S,k E G A,k F E F,k K J O,k K T M])
]
private def rsT1 : List (List Lit × List Cid) := [
  ([N G K M,N A E J,P A B D,N D E O,N E O R,N E I O,N M R S],[k A A G,k A A M,k A A O,k F E F,k F E D,k F D D,k J S S,k K K K,k E B G,k I A A]), ([P D E I,P L M Q,P B D E,P R S T,P A B D],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k F G Q,k F G R,k F G S,k F I A,k G Q D,k L O D,k L O G,k D D I,k F G F,k A A L,k D G D,k F D D,k F F T,k E R R,k K T A,k E O A,k D I D,k D E J,k F Q A,k F Q S,k F D E,k D G T,k G L K,k K R K,k D E I,k L A G,k A F B,k I E R,k I I E,k F Q B,k I D L,k G T A,k L F I,k E I S,k J I E,k E I F,k I F I,k L O I,k I R I,k I G Q,k K G O,k K S Q,k L A F,k F G I,k L M J,k E K R,k E F L,k E G E,k F D M,k L O K,k G S R,k J S R,k J I D,k K T M,k L O J,k E A L,k K J O,k L B G,k G R O,k I G K]),
  ([P J L O,P G K M,P A B D,P L M Q,P B D E,P R S T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O D,k L O L,k D D I,k F G F,k A A L,k F F T,k E O A,k D D R,k D I D,k D E J,k F Q S,k G J J,k G K I,k G L K,k D E I,k A F A,k J K G,k B Q D,k L A F,k G T A,k E B A,k J J Q,k E K R,k E I F,k G S B,k G T D,k K G O,k F Q B,k E A L,k A L K,k L F I,k E F L,k E G E,k K T M,k L B G,k K J O,k I G K,k G R O]), ([N J L O,N D J M,N A I L,P A B D],[k A A F,k A A K,k A A O,k E M G,k F F T,k I D Q,k L L O,k E B D]),
  ([P L M Q,P A B D,P B D E,P R S T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O G,k L O L,k D D I,k A A L,k D G D,k F D D,k F F T,k D E D,k F Q S,k G J J,k F D E,k G L K,k D E E,k J K I,k I I E,k A F B,k G T A,k L O O,k E I F,k L O M,k I G Q,k F E D,k J K K,k K K K,k E B G,k I A A]), ([P J L M,P A B D,P B D E,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k L O D,k L O G,k L O Q,k D D I,k F F D,k A A L,k E M M,k E S M,k F B B,k F D R,k D D O,k F Q L,k L K F,k L K I,k F Q S,k G J J,k G K I,k G T A,k G L T,k A F B,k I E R,k K K L,k L A Q,k I D L,k I D R,k B K J,k J E Q,k B R B,k E I R,k E I E,k A I G,k K G T,k G L G,k F G I,k E F E,k E F L,k E F M,k E F S,k L D E,k L A K,k K J Q,k I G J,k L D D,k G M M,k G L S,k E A L,k F E K,k L B E,k K J T,k I B S,k E B I,k J K L,k J S T,k F I A,k K T A]),
  ([P A B D,P B D E,P R S T],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O D,k L O G,k L O Q,k L O R,k F F D,k A A L,k F D D,k E O A,k G M E,k D F G,k E S B,k F D G,k D E D,k F Q S,k G J J,k G K I,k D E F,k D F F,k F I B,k D E E,k I E R,k L A F,k L A G,k D E G,k E I J,k A F B,k B J S,k E K S,k A F D,k K G Q,k L O O,k J E K,k I E L,k F G I,k I G I,k F I A,k E F L,k J E E,k K S R,k K T A,k K J T,k J S R,k L B E,k F D M,k F E G,k K S T,k L L M,k D O S,k J L S,k J S K,k L M E,k F D F]), ([N J K Q,N L M R,P J Q R,N D E F,N E I O,P G J L,N D F J],[k A A E,k A A G,k A A M,k A A O,k E J Q,k F F D,k E K O,k D G D,k J E E,k F D E,k K J T,k K J M,k L E A,k E G B]),
  ([P F L M,P D G L,N D E F,P R S T,N L M Q,P D J L,P B D J,P G J L],[k A A E,k A A G,k A A J,k A A M,k F F D,k A A L,k F Q S,k G D D,k G G J,k G J J,k G K I,k J Q K,k K J T,k E F R,k A M E,k I M D,k J E E,k E I R,k D O L,k J B L,k I A O,k F K E,k I F E,k L G O,k E G K]), ([P F G K,P B D J,N J L O,N L M Q,P R S T,N D E F,N A B D],[k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k F B B,k F F D,k E M G,k F A S,k F D K,k B M M,k A A L,k B O D,k D E D,k G D D,k G G J,k G J J,k G K I,k D E E,k L A K,k A K R,k B D B,k B J S,k E L G,k J G I,k L Q A,k D J E,k E K F,k L B D,k L B E,k I Q J,k J A K,k F D O,k F E G,k L E K,k L L M,k E G B,k E J Q,k K F I]),
  ([P B D J,N D E F,P B D E,N L M Q,N J L O,P R S T,P D J M],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k L O S,k F F D,k E F I,k E S E,k F A S,k F D K,k A A L,k L Q B,k A J A,k D E D,k F Q S,k G D D,k G J J,k G K Q,k B M L,k E F L,k D E E,k J A T,k J B D,k E F S,k A F B,k A K R,k B J S,k L O B,k I E F,k K F F,k E J D,k E T G,k L L M,k F B J,k J S D,k D J I,k I Q I,k I Q J,k F A B,k D O E,k K K F,k A B R,k B I I,k E G M,k F M E,k I F R,k L J R,k L J T,k L L T,k K M Q,k E K A]), ([N F G J,P D J K,N B I O,N L M Q,N A B D,P F G L],[k A A E,k A A G,k A A M,k F F D,k D R I,k E T G,k I A K,k J S F,k J B D]),
  ([N D E F,N L M Q,P B D E,N J L O,P R S T,P D J M],[k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k L O S,k L Q D,k E M M,k F F D,k F D K,k A A L,k D K A,k D K E,k D E D,k G D D,k G G J,k G J J,k B A K,k J E G,k D E E,k B B D,k K J T,k B D B,k J Q R,k E K F,k F A B,k L Q E,k J G I,k L B D,k D J E,k F D O,k A G Q,k J A K,k L E K,k A T K,k A T L]), ([N L M Q,N J L O,P R S T,P D J M,P B D E],[k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k L Q F,k F F D,k F G F,k E S E,k F A S,k F D K,k A A L,k D G D,k D E D,k G D D,k G K I,k G K Q,k F D E,k D E E,k J A A,k A K R,k B Q K,k I Q E,k I Q F,k E Q D,k J B S,k L A A,k F R A,k E O A,k B M O,k L A K,k E R I,k I O S,k E G M,k K E R,k F R F,k L G K,k L G O,k B T I,k K M B,k K K R,k F D O,k K M I,k A R B,k A R A,k D K E,k I Q A,k J A T,k D E O,k L L T,k L M E,k E L B,k E M A,k I O T,k K M E,k D J L,k E I D,k J R D,k L L M,k F E G]),
  ([N E F L,P B F L,N D E J,N A I O,N B F G,N F L M,P G J M],[k A A K,k A A M,k K F M,k E Q F,k D A B,k E G M,k I F K,k K F Q,k G M J,k D M L]), ([P F L O,P B E L,N A I O,N E F G,P E F O,N B I O,P E F L],[k B G O,k J B F,k I F I,k D K J])
]
private def rsT2 : List (List Lit × List Cid) := [
  ([P B D J,N D F J,N J L O,N E F G,P B D E,N B F G,P D J M,P R S T],[k A A A,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L Q G,k F G F,k D I K,k E M G,k E S E,k A A L,k D F S,k D G D,k F F T,k D I D,k D I J,k D E D,k D E J,k F Q S,k G D D,k G J J,k G K I,k F F O,k F D E,k D G T,k D E E,k D E I,k J A T,k G L E,k J A R,k A K R,k B J S,k B Q K,k D E O,k F D L,k I Q F,k I R S,k I M J,k I O B,k D G G,k G M D,k G A Q,k G B F,k D G K,k K R K,k L F I,k E M A,k I R G,k I R L,k L Q I,k I Q E,k K R I,k E F L,k B T A,k E G J,k L Q J,k L B G,k L E I,k F E G,k E J Q,k L L M]), ([P D J K,P L M Q,P B D E,P R S T,N D E K],[k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A Q F,k D I K,k B A K,k A A L,k D G D,k F D D,k F F T,k D I J,k D E D,k D E J,k G D D,k G G J,k G J J,k F D E,k D G T,k D E E,k D E I,k J R A,k G G K,k J K F,k B D B,k F E D,k D G G,k F R T,k J J I,k K R K,k G M D,k J I D,k D G K,k J A E,k F D F,k K Q R]),
  ([P F G J,N J L O,P B D E,P D J M,P R S T],[k A A B,k A A J,k A A K,k A A M,k L O S,k L Q G,k E S E,k F A S,k F D K,k A A L,k B K K,k D E D,k G D D,k G G J,k G J J,k D E E,k A K R,k B D B,k B J S,k I Q G,k I Q R,k J G I,k K F F,k L Q L,k D J E,k D K A,k I Q J,k L Q K]), ([P D F J,P F K Q,N D E K,N B I O,P B D E,N A B D,P F J M,N E L M,P F J L],[k A A F,k A A G,k A A K,k A A M,k J G T,k F G F,k A A L,k J A E,k D I D,k D E D,k K L L,k D E E,k A M A,k A K R,k D J I,k I Q J]),
  ([N E L O,P E F G,N A B G,N F J K,N D E J,P F J R,P J K Q],[k A A K,k B R K,k K Q L,k K Q R,k E F S,k D M L,k G M O]), ([N J L O,P D J M,P B D E,P R S T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k L Q G,k L Q M,k F G F,k D I K,k E M G,k E S E,k F A S,k A A L,k F F T,k B M M,k E J D,k E O A,k E T G,k E T I,k D I D,k D I J,k B K K,k D E J,k F Q S,k G D D,k G G J,k G J J,k G K I,k G K Q,k D G T,k B M L,k L L M,k L K M,k D E I,k F B J,k A K R,k B D B,k B J S,k B Q K,k B T L,k I Q F,k I Q G,k L M K,k L Q L,k D K A,k I M J,k I O I,k I R S,k J A T,k G A Q,k G B J,k G M D,k D F L,k F A T,k K R K,k L J D,k D F M,k I R G,k L Q O,k I R R,k A G R,k D O E,k E K A,k I Q I,k F A D,k I F M,k L Q Q,k I F I,k J A E,k G M I,k D M Q,k J B I,k G M O,k K F R,k E F S]),
  ([P D J M,P B D E,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k L O S,k L Q R,k D D I,k F F D,k F G F,k A A L,k D E M,k D D R,k D F B,k G D D,k G G J,k G L T,k J A T,k D F Q,k A F R,k D K A,k D K B,k E D R,k B A K,k J R B,k B K M,k B A L,k J A D,k J Q L,k L Q L,k F D G]), ([P E F G,N E F J,P B D E,P F G I],[k L M L,k F R A]),
  ([N D E F,N E F J,N J L M,N A B D,N D J L,P D G J,N F I O,N B I O,P F L O,N F L M],[k A A G,k A A M,k A A O,k E F S,k E F T,k E G E,k F D D,k A T E,k J B F,k L A O,k I J D,k F E D,k D J L,k J I K]), ([N D F J,N J L M,P R S T,P L M R,P J L O,P B D E,N F L M,N D E J],[k A A F,k A A J,k A A M,k A A O,k E J R,k L O S,k L Q S,k E I F,k A A L,k F D D,k F F T,k B R S,k A Q O,k D K D,k B L B,k F Q S,k G D D,k G J J,k G K I,k G K Q,k B D M,k B R R,k B K T,k I G Q,k J A S,k J B J,k K J O,k K G O,k K T Q,k A Q E,k J A E,k D O T,k L Q T,k E I O,k A D A,k E O A,k L A F,k D R S,k E K R,k A E K,k L R A,k A M G,k A M J,k F M B,k I F Q,k B G L,k L G G,k L G O,k L M J,k K M F,k K M J,k E M K,k E M I,k L I G,k F E F,k K M G,k L G L,k D Q T,k J I D,k K L S,k D J L,k E L M,k I R E]),
  ([N E F G,N D E F,N E I O,N J O R,N B E J,N B I O,P D F J,N A B D,N D J L,N J L M,N F J L],[k A A F,k A A G,k A A M,k A A O,k A L F,k E F L,k E E O,k F D D,k A L D,k K T M,k A J R,k D J E,k D B M,k F E D,k J A I,k F E G,k K K K,k L D K,k I K K,k E D A,k E K D,k K J S]), ([N G K M,N B E J,N A B D,N D E J,N E I O,P E F G],[k A A G,k A A M,k A A O,k F E D,k E R D,k E T S,k F D D,k B E S,k K K K,k K J S,k J D R,k E K D,k D J E,k I K K]),
  ([N D F G,N F G M,N E I O,P E F G,N J O R],[k A A F,k A A M,k A A O,k E J J,k E J D,k F F T,k K J G,k L I Q]), ([P F G J,N D G M,N J O R,N E G K,N A B D,N D E J,N B E J,P D F G,N E I O,P E F G,P D F J],[k A A F,k A A O,k I J R,k K J G,k A R Q,k F F T,k D J I,k A M S,k L I Q,k E G Q,k J R M,k L I M,k F B J]),
  ([P K M O,P L M R,N D E L,N D J M,N A B D,P R S T,P J L O,N G L M,N J L M,N D E J,P D F J],[k A A B,k A A F,k A A J,k A A M,k A A O,k D K D,k E I F,k A L L,k A L Q,k A A L,k F D D,k F F T,k A G O,k B K K,k B L B,k F Q S,k G D D,k G J J,k G K Q,k A R E,k B G G,k G J K,k I G Q,k J A S,k J B J,k J B Q,k K K K,k K I F,k E I O,k A E D,k L R D,k D L A,k L R E,k D B I,k J J Q,k K K E,k D B G,k D J L,k K J K,k J A Q,k L R F,k L R G,k E T J,k K K A,k D Q Q,k E D F,k I G O,k F K G,k I F F,k B J D,k L J Q,k L J T,k B F F,k L M J,k K M T,k L B S,k E M K,k F B I,k D Q M,k K M S,k J I A,k K M R,k D J I,k E K L,k I R D]), ([P D F G,P E F M,P L M R,P R S T,N G L M,P B D F,P J L O,P B D E,P E G I,P A D E,N J L M,N B E J],[k A A J,k A A M,k I J R,k A A L,k E T J,k F Q S,k G D D,k G J J,k D A M,k J B T,k K K A,k D A L,k D L Q,k E G M,k I F M,k F M E,k I F R,k I R Q,k L J Q,k L J T,k L M J,k K M R,k E K L])
]
private def rsT3 : List (List Lit × List Cid) := [
  ([P L M Q,P J L O,P R S T,P E L O,P B D E,N D E J],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A M,k A A O,k L O Q,k L Q S,k D D I,k D G R,k A A L,k F F T,k D K D,k D D R,k B L T,k D E J,k F Q S,k G D D,k G G J,k G J J,k G K I,k G K Q,k D G T,k G L K,k G L T,k D E I,k J A E,k J A S,k B J O,k B K B,k E I F,k D O T,k I G Q,k J B J,k K G O,k K I F,k A D D,k G I B,k G I K,k L F I,k L J D,k L R B,k A D J,k A L L,k J Q F,k L R I,k A E B,k L R D,k F B E,k F E D,k J J O,k J J Q,k K G K,k D J I,k D J L,k I J E,k J A I,k G A Q,k L D O,k K R K,k D Q M,k L R J,k D M T,k L R F,k G Q M,k K J K,k I F I,k E L K,k I R F]), ([P E F G,N D F G,N L M Q,N A I O,P E J O,N E I O,N E J L,P B D G,N B E L,N J O R],[k A A E,k A A G,k A A M,k A L B,k L R F,k F D R,k D G Q,k F F D,k E G M,k K J K,k K F K,k B I M,k D B S,k D M T,k B J G,k E L I,k B F D,k I M M,k K J T,k I F G,k E K F,k I A M]),
  ([P B E J,N E F G,P E L M,P B D E,N F J L,N L M Q,P R S T,N D E J],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k F A Q,k L Q S,k B R E,k D D I,k F F D,k A A L,k E M J,k D D O,k G A R,k L K F,k F Q S,k G D D,k G K I,k D M M,k G L T,k J B K,k J B L,k K G T,k E I M,k E I K,k I F G,k G L S,k D K J,k F F J,k A J S,k E E S,k L D L,k J B E,k E F S,k F M B,k I F Q,k L G O,k K M K]), ([N D F G,P E L M,P R S T,N L M Q,N E J L,P B D E,N F J L,N D E J],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k E S B,k L O S,k L Q S,k E I G,k B K L,k D D I,k D F T,k F D R,k F F D,k E J D,k A A L,k E M J,k D D O,k D D R,k F F O,k J E Q,k F Q S,k G D D,k G J J,k G K I,k G L T,k D J L,k J B L,k K G T,k L A G,k E I M,k L R L,k L R M,k D L A,k I M M,k E L G,k L A K,k E B M,k E J I,k F K E,k I F E,k L I J,k L G O,k G L S,k K M K,k F F J]),
  ([N B E J,P B D F,P R S T,P D F G,N L M Q,N E J L],[k A A E,k A A F,k A A G,k A A J,k A A M,k I J R,k D L B,k I M L,k D F T,k F F D,k A A L,k E O A,k E K F,k F F O,k G D D,k G J J,k G K Q,k J A G,k K J T,k L A A,k F K B,k F S I,k E D D,k L J T,k L B R]), ([P J L O,N D E J,P B D E,P R S T,P E L O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k L O S,k L Q S,k L R K,k D D I,k F F D,k F G F,k A A L,k F D D,k D K D,k E M J,k F B B,k D D R,k F Q S,k G D D,k G J J,k G K I,k G K Q,k D D J,k G L T,k A K Q,k J A E,k J A S,k D F Q,k E I M,k E I R,k E M B,k K I J,k K K L,k L A Q,k D M M,k J E O,k L R O,k D J I,k J E M,k I K B,k L R Q,k F A B,k E T O,k I F G,k J B K,k K K F,k E I K,k D K R,k G L S,k J B G,k F F J,k E G M,k F M E,k I F R,k L J T,k K O B]),
  ([N F G J,P E J M,P B D E,P R S T,P A D E,N D E L,N J L O],[k A A A,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k L Q S,k E T K,k F A S,k E O A,k E T G,k E T I,k A A L,k F F T,k E M J,k L L M,k L K M,k F Q S,k G D D,k G J J,k G K Q,k L L O,k F B J,k A K R,k L O A,k J R Q,k E G M,k D J I,k I F R,k I Q J,k E J S,k K J D,k K T R,k L Q T]), ([N D E J,P E L O,P B D E,P R S T],[k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k L Q S,k L R R,k A A L,k F D D,k F F T,k D K D,k E M J,k E M G,k F A S,k F D K,k D E D,k D E J,k F Q S,k G D D,k G J J,k G K I,k B D M,k L L O,k B R D,k D E E,k D E I,k J A E,k B J Q,k D Q A,k E I J,k A K R,k I M J,k A D D,k I G R,k K G Q,k G A Q,k L R S,k J F M,k L A G,k D J E,k E K S,k I Q J,k I Q K,k I Q L,k E J S,k D J L,k A R T,k J R R,k F E G,k L L M,k D R B,k K K K,k F E D,k J I D,k K R K,k L Q B,k F M B,k I F Q,k L G I,k L G O,k L M E,k K M E,k E M A]),
  ([P M R S,P D E F,P B D E,P J L O,P F J L,P L M R,P R S T],[k A A K,k A A M,k D I B,k G M D,k L M J,k A A L,k D I A,k L G G,k D E D,k F R F,k G K G,k E O J]), ([P F J L,N G O Q,N D J L,P B D E,P R S T,P A D E,P D E J,N G J L,N E J L],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A T E,k L O S,k F F D,k E M G,k A A L,k F D D,k F F T,k A T F,k E K J,k B R S,k D E J,k F Q S,k G D D,k G K I,k A L M,k G K L,k D E I,k I F S,k I I A,k J B Q,k B Q A,k L A Q,k G Q O,k G S E,k E M B,k E M D,k E Q O,k I F K,k F Q B,k L S A,k G S S,k L F I,k E I A,k B I O,k L I Q,k E G T,k K O Q,k E L M,k I R K,k D J L,k J I K,k F E D,k F E F,k L A O,k K O S,k I A D,k E I O]),
  ([P D E F,N F J L,N D F G,N G J M,P R S T,N A B D,N E J O,N D E L],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k E J E,k D J E,k D J A,k D D I,k F F D,k F G F,k F A S,k A A L,k D F S,k F D D,k F F T,k D D R,k F Q S,k G D D,k G K I,k F F O,k D D J,k G L T,k A F A,k A K Q,k D F Q,k D R E,k K Q B,k I J T,k A R L,k A E E,k E O L,k E O Q,k A R K,k G L K,k J A I,k D K I,k E I R,k F D R,k J B D,k J B L,k K Q A,k J F F,k D L E,k E M R,k D J L,k A B E,k G L S,k G T G,k I F J,k L I J,k I O F,k E E K,k E L G,k L A K]), ([P E F G,N M O T,N D F G,P R S T,N E J O,P F G M],[k A A A,k A A D,k A A G,k A A J,k A A M,k A A O,k K K M,k B T J,k D G D,k L J M,k F B T,k E J K,k D D K,k K O I,k G L T]),
  ([N L M Q,N D E F,N E J O,P R S T,N F J M,N F J O,N D F G,P F G M,N D L M,P B D F,N D J L,N D E L],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k B E K,k E M B,k E I R,k D D I,k F B B,k E M Q,k F A T,k A A L,k B E E,k E M S,k D D O,k G L J,k L K F,k L K I,k B L G,k F Q S,k G D D,k G J J,k E M L,k L S E,k G L T,k I G S,k A K R,k E F L,k D F O,k K Q A,k L D M,k I Q K,k L B B,k E M R,k E G G,k E K D,k F E G,k G L S,k A E G,k L D K,k D Q K,k K J S,k K O F,k L M E,k E K E]), ([N D F G,N D E L,P R S T,P D E J,P B D E],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A Q I,k A Q L,k L O S,k L Q S,k D D I,k F F D,k F G F,k E J D,k A A L,k D F S,k F D D,k F F T,k E M G,k D J E,k E M J,k B B O,k D I D,k D E J,k F Q S,k G D D,k G K I,k F F O,k D D R,k E L S,k D E I,k J A B,k L A F,k L A G,k L A L,k G L T,k A K R,k I J I,k D F Q,k K Q B,k G B F,k B L J,k A R L,k D M R,k E S L,k A R K,k L E R,k D K I,k D A T,k J B D,k L S B,k L S D,k A L A,k A L M,k E I A,k F S O,k J A I,k B I O,k L D O,k L I Q,k E G I,k E J J,k K O M,k L S F,k D G S,k G L K,k K G F,k E F L,k K T M,k L B B,k F E D,k F E G,k J D G,k K O T,k L D K,k A R F,k E G D,k D K F,k K G G,k J B B,k E K D,k I Q K,k F B D,k G L A,k L M J,k E K L,k E M O,k I R T,k K O S,k I F O,k E I O,k G T Q]),
  ([P B D F,P D F M,N B I O,P J L O,N J L M,N G L M,N A I O,P D F G],[k A A A,k A A B,k A A F,k A A G,k A A K,k A A M,k J A L,k D F A,k I R Q,k D D I,k F G F,k B R T,k J D E,k D I D,k B R S,k I K B,k B M Q,k E T J,k F A D,k J B T,k I F M,k D L Q]), ([N M R S,N J L M,P B D E,N D I O,P D F G,N J O R,N A I O,P A D E,N E J O,N D J L,N A B D,N B I O,N G L M,N F M R,N D G M],[k A A D,k A A F,k A A K,k A A M,k A A O,k E K L,k D J O,k E L M,k F B R,k E M G,k F F T,k K O Q,k A F A,k L S I,k D J I,k J J O,k F B I,k K O S,k E I O,k I A F,k I I D,k E K R,k E Q O,k J A M,k G T J,k L I Q,k E G T])
]
private def rsT4 : List (List Lit × List Cid) := [
  ([P F G J,P K Q R,N B I J,P B D E,N J L R,N E G K,P E F J,N F I O,P J L O],[k B E Q,k L A F,k I K A,k L I F,k E G Q]), ([N B D F,P F G I,P J L O,P L O T,N J L M,N B I J,P B D E,N J L R,N E G K,P E F J,N F I O,N D E M,N E M R,N D E L,N E L Q,N A B D],[k A A A,k A A F,k A A M,k D J I,k D J K,k J R F,k J S J,k F B J,k L S K,k E T G,k E T J,k G L F,k L J Q,k L G F]),
  ([P L M Q,P E F J,P B D E,P D F G,N D E M,N D E L,P R S T,N E J O,N D J L,N F M R,N E J L,P E F G,N G I R],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O Q,k D D I,k E J A,k F G F,k E M G,k A A L,k D F S,k F D D,k F F T,k B B O,k B J M,k B L F,k D I D,k D D R,k D E D,k F Q S,k G D D,k G G J,k G K I,k F F O,k D D J,k B T F,k D G T,k G L K,k L J D,k E L S,k G L T,k B T M,k A K Q,k B K R,k E M E,k J J M,k A K R,k B L L,k K Q B,k D M Q,k B O R,k F A F,k A R L,k F A J,k K O R,k A O R,k D J Q,k J A Q,k L S J,k D I A,k G L S,k G M D,k L M J,k G L O,k B L I,k E T D,k G L A,k F D T,k I Q M,k E L E,k K G D,k L S L,k F S I,k I K B,k L J Q,k E T J]), ([P B D F,N J M R,P J M O,N B I O,P D F L,N G J L,P D F G],[k A A D,k I O L,k F B Q,k J D A,k J D F,k E T M,k I K B]),
  ([N D E F,N D E L,P B D E,P R S T,N D E M,P D E J],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k L Q S,k A L R,k A Q I,k A Q L,k A Q Q,k L S G,k D D I,k I J L,k F F D,k A A L,k D F S,k F D D,k F F T,k E M J,k E M G,k B B O,k D E J,k F Q S,k G B I,k G D D,k G J J,k F F O,k D D J,k D D R,k E L S,k D E I,k I I F,k J A B,k G L T,k A K R,k G B J,k K O J,k K Q B,k B S F,k A R L,k J R E,k E G K,k A R K,k E F O,k F A J,k B G I,k D K I,k K O R,k L D M,k L D O,k J B D,k A O R,k E G G,k E G I,k D J Q,k K J T,k K O M,k L S M,k E I R,k E K F,k E M B,k E M M,k F B B,k F D R,k J B L,k K Q A,k G L J,k L I D,k A R D,k I Q M,k D L E,k E M R,k E L E,k G L S,k L S O,k D J I,k A M A,k J F L,k J R F,k K F D,k F T B,k F B J,k G T F,k L I I,k E D I,k K K E,k K O G,k L M E,k E L F]), ([P E L O,P B D E,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k L R T,k D D I,k F F D,k B T J,k A A L,k D F S,k D G D,k F F T,k B L T,k G D D,k G K Q,k F F O,k F B T,k F D E,k J A B,k J A E,k J A F,k D D K,k J D D,k B L A,k L S G,k L S Q,k G L T,k A F J,k A M D,k I J T,k K Q B,k I K B,k E O R,k D M R,k E O A,k J A I,k F L S,k K T Q,k L A A,k E J R,k E K F,k G L K]),
  ([P J L M,N F G O,P B D E,P R S T,N F G J,N F G L],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L S R,k D D I,k F F D,k F A E,k D R I,k A A L,k D F S,k F F T,k E I T,k L K F,k B J E,k F Q S,k G D D,k G K Q,k F F O,k G L K,k G L T,k L I D,k F A B,k F B B,k E T Q,k I O K,k J D B,k B I Q,k A K L,k I F L,k K F D,k G B O,k A B K,k I A T,k L B R,k D M D,k D L M,k I Q D,k J B S,k E Q D]), ([P F J M,P E F G,P B D E,N E I O,P J M O,N G I O],[k K J Q,k K T R,k L Q T]),
  ([N E F J,N F J M,N G I O,N J L Q,P B D E,P E F G],[k A A F,k A A K,k A A O,k E O O,k E O M,k L Q T,k F F T,k K T Q,k L L O]), ([N J L O,N F J M,N B I L,P B D F],[k A A F,k A A K,k A A O,k F A S,k F F T,k I Q J,k L L O,k E J S]),
  ([P D F G,P B D F,P R S T,P B D E],[k A A A,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A G G,k L O S,k L Q S,k L S R,k F G F,k B T J,k A A L,k D F S,k D G D,k F F T,k D K D,k E M J,k E I T,k D I D,k D E D,k D E J,k F Q S,k G D D,k G J J,k G K Q,k F F O,k F B T,k F D E,k K R B,k D E E,k D E I,k J A G,k D D K,k J D D,k A K R,k B T L,k G L T,k I K B,k I Q I,k I O G,k D F Q,k E O A,k F A D,k L S S,k G B J,k L S T,k J A O,k E T J,k L T B,k A O J,k L J A,k B K T,k J A S,k J B T,k L T A,k E I L,k E M B,k E M D,k D L Q,k I J S,k A L O,k L J D,k I F M,k J A I,k L S I,k I R O,k L D O,k E K K,k D M S,k E G I,k K I E,k K O M,k F M E,k E K L,k L J Q,k L M J]), ([P E F G,P F G M,N E J L,N D F G,P R S T,N E J O],[k A A A,k A A B,k A A E,k A A G,k K G F,k L S E,k D D I,k F F D,k G L J]),
  ([P J L M,P E F K,N E L O,P R S T,N F K R,P B D F],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k D D I,k F F D,k A A L,k F F T,k G L J,k L K I,k G D D,k G J J,k G L K,k A K R,k F B B,k I Q K,k E K D,k E K E,k K J S,k L M E]), ([P E F J,P J L O,P B D F,P R S T,P B D E],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k L Q S,k L S R,k L T D,k D D I,k F G F,k A A L,k D G D,k F D D,k F F T,k D K D,k B K T,k E I T,k E J D,k D D R,k D I D,k F Q S,k G D D,k B L B,k B E Q,k D D Q,k G L T,k A K Q,k J A S,k A Q M,k K Q M,k A K R,k D F Q,k I J T,k I K A,k A L O,k D B A,k J A I,k E I B,k L D O,k B I O,k E G I,k L I Q,k K O M,k E J J,k L T E,k D M A,k E F L,k E F O,k L B B,k L D G,k F E G,k E L O,k L D K,k B B G,k E G D,k K O K,k L T F,k E M D,k J J Q,k K G G,k F E D,k E K D,k J D G,k I Q K,k F B D,k B L M,k G L A,k E I Q,k L M J,k G T Q,k E K L,k I F O,k I R T]),
  ([N J L M,N G O Q,P R S T,P B D E,N G J L,P J L O,N E F J],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k L Q S,k L S R,k E Q O,k F D G,k E O L,k D D I,k B T K,k A A L,k F D D,k F F T,k D K D,k B K T,k E I T,k B R S,k D D R,k F D B,k D E J,k F Q S,k G D D,k G K I,k K R B,k B L B,k B R R,k D E I,k A K Q,k J A S,k J B Q,k B Q K,k A Q M,k I K A,k I O A,k L S B,k G B F,k D M G,k D M S,k L F I,k K G I,k I R J,k F E D,k I F K,k L A O,k D L K]), ([P J L O,P B D F,P R S T,P B D E],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L S R,k L T D,k L T G,k D D I,k F F D,k F G F,k A A L,k F F T,k B K T,k E I T,k E J D,k D D R,k D I D,k D E J,k F Q S,k G D D,k G K I,k B L B,k G L T,k D E I,k A K Q,k B Q D,k L A F,k A Q M,k B G B,k D F Q,k E O R,k I J I,k E Q E,k B M T,k G B F,k J A K,k L F B,k L T I,k G L K,k L A Q,k E K F,k F D R,k I O E,k J B S,k K E T,k I F J,k I A R,k D M G,k I K A,k I O S,k E Q T,k E R I,k J B M,k L A K,k D L G])
]
private def rsT5 : List (List Lit × List Cid) := [
  ([P B D F,P B D E,P R S T],[k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k L Q S,k L S R,k L T D,k L T J,k A A L,k F D D,k F F T,k E M J,k E J D,k E S E,k F A S,k F D K,k D E D,k F Q S,k G D D,k G J J,k G K I,k B D M,k L L O,k D E E,k K Q Q,k L A G,k B E F,k D Q A,k A K R,k B Q K,k E K S,k E Q R,k E M L,k I Q F,k I Q J,k L T B,k I Q L,k K E R,k K Q T,k A D D,k E I J,k D J L,k I G R,k K Q S,k J R D,k E M K,k F E G,k L L M,k D R B,k K G E,k K K K,k K Q R,k G M D,k E M A,k L O T,k L M E,k F M B,k L G I]), ([N J L O,N D J M,P D F K,N D I L,P D F G],[k A A F,k A A K,k A A M,k A A O,k F D K,k F F T,k J G I,k L L O,k E T G,k J R Q,k L L M,k F B J]),
  ([P G J L,P B D E,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k L Q S,k L S R,k L T K,k F F D,k B T J,k A A L,k D G D,k D K D,k E M J,k D J E,k D J I,k D E D,k G D D,k G G J,k G J J,k G K Q,k F B T,k D E E,k L I D,k D D K,k B D B,k G L T,k J G I,k L T L,k L O A,k B K T,k J A S,k J B T,k E G M,k E M D,k J J O,k I K O,k F B E,k E I O,k K I I,k K O S,k F R M,k F B I,k L J Q,k L M J]), ([N J L M,P B D E,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k L Q S,k L S R,k L T K,k L T M,k D D I,k F G F,k A A L,k F F T,k D K D,k D J E,k D J I,k B T K,k E Q O,k E T J,k F D I,k F D K,k D I D,k F Q S,k G D D,k G G J,k F D B,k B K T,k D D R,k J A S,k J D E,k J Q A,k A F B,k B L B,k G L T,k J J M,k J J O,k I K A,k L I Q,k F A F,k B S M,k D R L,k E G T,k F B J,k I G O,k K O Q,k L I M,k F A I,k D Q R,k L M J,k K G I,k G L A,k E T S,k F D T,k I E K]),
  ([P B D E,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k L Q S,k L S R,k L T K,k L T M,k L T O,k D D I,k F F D,k F G F,k A A L,k F F T,k E E E,k D J E,k D J I,k F D K,k B D S,k G B T,k G L J,k L K F,k L K I,k G D D,k G J J,k G L K,k A G A,k B K T,k B B O,k G L T,k A K R,k E S M,k F B B,k F D R,k J B D,k D F Q,k I Q G,k J F L,k J G J,k J S B,k J S D,k A M A,k J S E,k E T S,k F A J,k F B J,k K F D,k D A T,k K O R,k K O T,k I K A,k A R G,k E I A,k A O R,k B I O,k D J Q,k L I M,k I Q M,k E G Q,k K K E,k K O O,k L M E,k E L F]), ([N F G K,P E G K,N D I O,N L M Q,P B F L,N D J L,P F G L,N A I O,P A B D,P D E J,N J O R,N K R S],[k A A E,k A A G,k F A A,k F F D,k K O O,k A Q T,k I F S,k A Q S,k I F A,k I L S,k D L F,k E E I,k I B G,k K L K,k J O T]),
  ([N D E G,P D F K,N D J L,N A I O,N J O R,N K R S,N D I O,N B D E,N L M Q,P D E J,N E I O],[k A A A,k A A B,k A A E,k A A G,k D I Q,k D S J,k D S K,k E M B,k D S O,k B D L,k D D I,k E M M,k F B B,k F D R,k F F D,k G D R,k A S S,k B B O,k A T M,k G E E,k K K F,k G F A,k J Q K,k B J L,k F A B,k K E T,k E E S,k L T R,k K F G,k D S D,k J G D,k J O G,k E Q B,k L D E,k K A R,k E F E,k I F A,k I M A]), ([P F G K,P B E G,P E F L,N B I O,P G K R,N E I L,P G K L],[k A A K,k K F G,k L E E,k A J L,k J B F]),
  ([N G K Q,P G K R,N J O R,N A I O,P D G J,N B D E,N D I J,P F G J,P E F L,N B I O,N E I L,P G K L,N D J L,P E K L,P E G J,N E G K],[k E L Q,k B J A,k E D I,k A F A,k B I T,k L T T,k G T F,k E O D,k D L D,k J D Q,k I L R,k D I O,k G T D,k I F A,k E A L,k K B A]), ([P D F K,N K R S,N D J L,N L M Q,N D I O,N B I O,N J O R,N B D E,P E G J,N A I O,P D E J,N E I O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k E M B,k A M T,k D S O,k L T S,k J G R,k F B R,k D F T,k E M M,k E S M,k F D R,k F F D,k F G F,k G D R,k J O K,k A F A,k F F O,k A T M,k J G O,k G E E,k D F Q,k E T Q,k G T J,k L I O,k J Q K,k E R G,k B J L,k E Q D,k M A A,k L B E,k L I M,k F B J,k J R L,k J R T,k J S D,k A O I,k J B D,k J O T,k K L J,k D M D,k J D Q,k D Q E,k E B L,k I A G,k I L O,k I F A]),
  ([P A B D,N E F G,N D J L,N L M Q,N M O T,P R S T,P F G M,P F G L,N F G K,P D F J],[k A A A,k A A B,k A A E,k A A J,k A A M,k E M B,k E B L,k D D I,k F F F,k A A L,k F Q L,k L K F,k F Q S,k G G J,k G T B,k G L T,k D T G,k A S D,k J Q D,k J Q K,k L J M,k E Q D,k E O I,k I L O,k K A Q,k I F A]), ([N E F G,P E K Q,N L M Q,N D G K,N D J L,N M O T,P R S T,N F G K,P D E G,N F J L,N G M Q,N G L Q],[k A A E,k A A J,k A A M,k L T Q,k E O G,k E O F,k F F F,k A A L,k G D D,k G K I,k L A K,k E F F,k E R I,k J F D,k M A D,k D I T,k D J L,k J S A,k A I I,k J B D]),
  ([N K Q R,P D E G,N L M Q,N G L Q,P F G J,N D G K,N D J L,N M O T,P R S T,N F G K,N F J L,N G M Q],[k A A A,k A A B,k A A E,k A A F,k A A J,k A A M,k L T Q,k J G R,k F F F,k E S T,k F B J,k A A L,k M A E,k G G J,k J D Q,k D S F,k K L B,k K L J,k A O L,k J O T]), ([N E G K,N F G K,P D G J,P G K R,N D J L,P E G J,N L M Q,N D G K,N M O T,P R S T,N F J L],[k A A A,k A A B,k A A E,k A A F,k A A J,k A A M,k E M B,k L T Q,k D D I,k J G R,k D F T,k E L D,k E S M,k F F F,k F F G,k A A L,k D S J,k F F O,k F Q L,k L K F,k L K I,k F Q S,k G D D,k G G J,k G J J,k G T J,k G L T,k J O K,k B J S,k E T Q,k L I O,k L I Q,k M A F,k L I M,k E O D,k M A A,k J D Q,k D M E]),
  ([N F G K,N K R S,N D J L,P D E J,N L M Q,P E G J,N M O T,P R S T,N F J L],[k A A A,k A A B,k A A E,k A A J,k A A M,k F A A,k E M B,k A M T,k L T Q,k D D I,k E S M,k F F F,k A A L,k L K F,k F Q S,k G D D,k G G J,k G J J,k G L T,k M A B,k A R T,k M A G,k A O D,k B E T,k B I R,k D I T,k B G K,k K K F,k K J T,k F A B,k E E S,k L T R]), ([N D E G,N D F K,N J O R,P F G K,N A I J,N D I O,P D E F,P D E J,N F J L,P G K L,N B D E],[k A A F,k A A G,k D I Q,k D S J,k F G F,k K E T,k D F Q,k A L O,k J O G,k G T B,k L B B,k E A A,k F E G,k L D K])
]
private def rsT6 : List (List Lit × List Cid) := [
  ([N K R S,P E G J,N F J L,N D J L,P D E J,N L M Q,N M O T,P R S T],[k A A A,k A A B,k A A E,k A A J,k A A K,k A A M,k E M B,k L T Q,k M A I,k D D I,k F B B,k F D R,k F F F,k A A L,k B B O,k B O D,k J G Q,k F Q L,k G E E,k L K F,k F Q S,k G D D,k G G J,k G J J,k G K I,k K F K,k G L T,k L A K,k D S D,k M A B,k E L G,k E R I,k M A J,k A O I,k J F D,k J G F,k J O T,k E R G,k E E D,k L D E,k L E E,k A T J,k I G A,k J A I,k J O J,k A T I,k D J E,k E Q D,k I F A,k J Q K,k I L Q,k I B K,k D K Q]), ([P F G K,P K M O,N D I O,N J O R,N A I J,P D E J,N F J L,P G K L,N B D E,P F K L,N F I O,N E I L],[k A A K,k A A O,k L A J,k K F G,k E R R,k E R D,k D S D,k B D B,k J G D,k J G F,k E O T,k M A J,k J Q J]),
  ([P E G J,P D E J,N F J L,P R S T,N M O T,N D J L,N L M Q],[k A A A,k A A B,k A A E,k A A F,k A A J,k A A M,k A A O,k A M T,k L T Q,k E M B,k M A K,k D D I,k J G R,k F B B,k F D R,k F F F,k A A L,k D G M,k G L G,k L M E,k A O T,k F Q L,k G E E,k L K F,k G G J,k G K I,k D G O,k E T I,k B J L,k G L T,k L I E,k M A L,k E O D,k E T S,k J D Q,k J Q Q,k D I O,k E A L,k G T D]), ([P D G J,N F G O,N E F K,N L M Q,N D J L,N D G L,P R S T,P D F G,N E G J,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k E M B,k E L G,k L T Q,k D D I,k D F T,k F F D,k A A L,k D S F,k D D O,k F F O,k L I B,k F Q S,k G D D,k G G J,k G L T,k J Q M,k E R A,k E Q S,k B B B,k I G D,k J A M,k G L S,k G F O,k A D F,k F F J,k L B R,k L B Q,k D O J,k E Q D,k A M D,k I L G,k J O T,k D K L,k E E D,k I B M]),
  ([P E F G,N L M Q,P R S T,N G J L,N D J L,N D G L,N E G J],[k A A E,k A A F,k A A G,k A A J,k A A M,k L T Q,k E G O,k E Q Q,k D F T,k E S M,k F B B,k F F D,k A A L,k A L B,k F F O,k K F D,k D F B,k G G J,k G K Q,k D S F,k J O E,k M A O,k J F J,k J F K,k E Q D,k D I T,k J Q K,k L A A,k F I G,k G D E,k E A D,k L J T,k L B R]), ([P J L M,N G J L,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L T Q,k D D I,k F F D,k F G F,k F D K,k A A L,k F F T,k D D O,k G L J,k L K F,k D F B,k F Q S,k G G J,k G J J,k G K I,k G L K,k G L T,k J R B,k K K L,k L A Q,k E S M,k F B B,k D F Q,k D S R,k M A M,k B I J,k E Q T,k E R I,k J Q R,k L A K,k M A Q,k B O D,k E O A,k I G T,k J Q A,k L A G,k D T G,k J E S,k E Q S,k D I T,k G L S,k I D E,k I E S,k F F J,k E B I,k J L B,k J T S,k F I M,k L G O]),
  ([P D E G,P F J L,P R S T,P J L O,P L M R,N G M R,P B D F,P A B D,N J L M,N D J L,P E G J],[k A A J,k A A M,k B R S,k J J K,k A A L,k E R L,k G K I,k L M J,k B Q A,k L G G,k J D M,k F I M]), ([P B D F,P A B D,P L M R,P R S T,P J L O,N J L M,N D J L,N E J O,N E J L,N G M R,P E G J,N F L M],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k E B A,k B K S,k K K O,k D D I,k A A L,k D F S,k F D D,k B K R,k B T K,k D D R,k D E J,k F Q S,k G K I,k F F O,k K T O,k D T A,k F D B,k G L T,k D E I,k A F A,k I F A,k G S B,k A F B,k F Q B,k I D M,k L M O,k A M F,k I I A,k L F E,k M A S,k D S J,k K F O,k K L G,k F E D,k F E G,k L A O,k K O T,k I A B,k D S T,k E B G,k J I J,k J L A,k K B D,k F I M,k E S S,k L G G,k L M J]),
  ([N D E G,N F M R,P R S T,P L M R,N J L M,N D J L,N B D F,N E J O,N F J O,N E J L],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A O,k L T Q,k D D I,k F G F,k E M G,k D S J,k D S L,k B B O,k D I D,k D D R,k K G I,k G L T,k D B M,k D F Q,k K O R,k F E G,k F A J,k L D K,k K L I,k E A A,k D S D,k J J O,k J J J,k E O T,k E Q G,k J G D,k L M J,k F B D,k G L A]), ([P A B D,N D J L,N J L M,P F G J,P L M R,P R S T,P J L O,P E G J,P L M Q,P D G J],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k D O T,k E B A,k E M E,k L O S,k D D I,k J G R,k F G F,k A A L,k F F T,k A D O,k A F S,k A F T,k B B O,k D D R,k A D S,k D I D,k D E J,k F Q S,k G D D,k G K I,k E L S,k G L T,k A B B,k D E I,k A F A,k I F A,k I I D,k A K Q,k J B J,k B Q D,k A F B,k D F Q,k F L R,k G T D,k K A O,k K A T,k G S B,k B E G,k B L K,k D B A,k F Q B,k E M L,k D T E,k E A R,k L F I,k A Q S,k B B A,k L I Q,k E A Q,k K B B,k M A T,k A G M,k J D J,k B S E,k E A F,k A T I,k L D O,k E A E,k K A S,k M B A,k J J K,k J R S,k D Q T,k E D L,k E R K,k E R L,k E R O,k G T F,k I G F,k D I A,k G M D,k L M J,k L D G,k G L O,k G L A,k D T K,k F D T,k J J E,k I E I,k E O G,k E R D,k I K D,k J J G,k D K L,k D O M,k K L D,k L I F,k F B J]),
  ([N D J L,P L M R,P R S T,N J L M,P E G J,P F G J,P J L O,P L M Q,P D G J],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L T Q,k M B B,k D D I,k J G R,k F G F,k A A L,k F D D,k F F T,k D I O,k D I Q,k D I T,k B B O,k D D R,k D I D,k F Q S,k G D D,k G G J,k G K I,k J D Q,k J J K,k J J L,k E L S,k G L T,k J O K,k B L R,k E S Q,k A F B,k L I Q,k E S T,k L A O,k D Q T,k E O G,k L I M,k J J M,k E O D,k D J E,k L A J,k E R D,k I E I,k J D S,k F D T,k J A I,k G L A,k L D F,k L M J,k E R L]), ([P B D F,N G J L,P R S T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L T K,k M A R,k D D I,k F G F,k F D K,k A A L,k F D D,k F F T,k A F F,k D R S,k E K R,k E Q O,k E T J,k F D G,k F D I,k D D R,k D E J,k F Q S,k G D D,k G G J,k G K I,k M B D,k G L T,k D E I,k I G G,k J A S,k J K T,k D F Q,k A D M,k A G L,k F S L,k E E O,k E E Q,k L F I,k B R R,k J A K,k J B F,k J I L,k K F Q,k A D T,k D K A,k D S Q,k D Q B,k F I M,k I E S,k A D B,k J O Q,k L G G,k L G O,k L M J,k J T O,k J T R,k E S F,k L I G,k F E F,k L G L,k D O R,k K F O,k J T E,k D M G,k E R L,k J I G]),
  ([P F J O,N E G K,P B E J,N B D F,P E G J,N D I O,P J L O,N J L M,N A I O,P D F L,P D E F],[k B R R,k J O G,k I G B,k E O L,k J Q F,k G R E,k I I S,k D K Q]), ([N E G K,N E F G,P L M Q,P R S T,N A D J,N B D L,N M R S,P F G M,P B E J,N B D F,P E G J,P J L O,N J L M,P D F L,P D E F,N K R S],[k A A F,k A A J,k A A M,k A A O,k D O T,k E R G,k A A L,k F F T,k B E D,k D E J,k F Q S,k G G J,k G G L,k D E I,k B B R,k M B F,k E O R,k L D E,k L D F,k D Q E,k E B L,k E R L,k G R K,k G S M,k F O E,k D K Q,k K D I,k I Q T]),
  ([P D E F,N M R S,N J L M,N A D J,P J L O,N B D F,N B D J,P D E G,P L M Q,P R S T,N B D L,P E G J,P D F L,N K R S,P F G J],[k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k D O T,k D F E,k A O B,k F G F,k E B J,k A A L,k F F T,k B E D,k D I D,k B E J,k G D D,k G G J,k G K I,k G G L,k B B R,k B D A,k B D F,k J O K,k J O Q,k J D Q,k L I Q,k E D O,k E O G,k M B G,k A O F,k J G F,k J J R,k F D T,k F E F,k J O R,k J Q T,k L A M,k E D T,k D T Q,k G T R,k J Q F,k D K J,k E O L,k I K G,k J B E,k E O T,k L D J]), ([N M R S,N B D L,N J L M,P J L O,N B D F,N B D J,P D E G,P L M Q,P R S T,N A D J,P E G J,P D F L,P F G J,N G J M],[k A A A,k A A F,k A A G,k A A J,k A A M,k A A O,k E B A,k A O B,k G S O,k F D M,k A A L,k F D D,k F F T,k B E D,k G G J,k D E S,k G G L,k J O K,k J O Q,k G L G,k L I Q,k M B I,k A L F,k D M D,k K G F,k K G G,k D R L,k F B E,k F B I,k J R A,k L I L,k G T S,k E T S])
]
private def rsT7 : List (List Lit × List Cid) := [
  ([P B D L,N B D J,P J M O,P F G J,N B D F,P R S T,P D L O],[k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L T Q,k A J J,k I S F,k F G F,k A A L,k F F T,k F T T,k D I D,k F Q S,k G G J,k B D I,k I F B,k B B R,k B D A,k D I O,k D J E,k D J G,k D K A,k D K D,k J D Q,k J Q G,k J Q T,k K D G,k F D T,k E O O,k J G J,k G Q J,k D Q E]), ([P G K M,P F G K,N D I O,P D E F,N J L M,P J L O,N F L M,P E G K],[k K T M,k K F O,k B R S,k J O J,k B R R]),
  ([N M R S,P D E F,N B D J,N A D J,N J L M,P J L O,N B D F,N F L M,N B D L,P L M Q,P R S T,P E G J,P F G J,N G J M],[k A A G,k A A J,k A A M,k A A O,k D O T,k A F J,k E A B,k A A L,k F D D,k B E D,k M B J,k G G J,k G K I,k G G L,k A K T,k A L E,k D S J,k D T G,k M B L,k F E D,k F E F,k J R A,k L A O,k D T Q,k A D K,k J Q F,k E O L,k J O G,k L D J,k D O F,k E O T,k A L S,k I K G,k J O S,k D K J,k E E A,k G T R]), ([P D E F,N J L M,N B D F,P J L O,N G J M,P L M R,P R S T,N B D J,N A D J,N F L M,N B D L,P L M Q,P E G J,P F G J],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A F J,k E B A,k M B M,k F G F,k E B J,k A A L,k F D D,k F F T,k B E D,k D I B,k F Q T,k G G M,k G M D,k L M J,k D I D,k D E D,k G G J,k G K I,k D D J,k G G L,k D I A,k I E O,k J J T,k G L A,k B D A,k G L S,k G J I,k G K G,k J D Q,k F B D,k F D T,k L I K,k K G E,k K T L,k E O G,k D S Q,k D T Q,k J J E,k G F B,k D T G,k K T K,k M A L,k F E D]),
  ([N G K M,N J L M,P E F G,N D I O,P J L O,N G M Q,N B D E,N A D J,N E I O],[k A A G,k A A M,k A A O,k F E D,k E T S,k F D D,k J R A,k K K K,k G T S,k D S Q,k D R L,k J O Q,k K G F]), ([P K M O,P F G J,N G J O,N B D G,N B D F,N A D J,P J L O,N J L M,P L M R,P R S T,P E F K,P G K M],[k A A D,k A A F,k A A J,k A A M,k A A O,k E A K,k L I A,k A A L,k A D Q,k G L T,k G G J,k G J J,k J Q Q,k K J S,k D O M,k B S M,k L I M,k F B J]),
  ([N G J L,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L T Q,k M A R,k M B E,k D D I,k B T K,k F F D,k F D K,k A A L,k F F T,k D A J,k E F B,k E K R,k E Q O,k E T J,k F D G,k F D I,k F D B,k D D R,k D F A,k D E J,k F Q S,k G D D,k G G J,k G J J,k G K I,k M B D,k D E A,k G L T,k D E I,k D S O,k D T O,k B E D,k I G G,k J A S,k B K D,k G E B,k G E T,k B E B,k A I E,k K R K,k L F I,k M B K,k D T A,k M B O,k D S D,k D S E,k D S F,k K J G,k K J O,k L I Q,k E E O,k M B Q,k K G K,k M B R,k F B E,k K G G,k B L B,k J O Q,k B K T,k I I R,k I F T,k D L F,k G R D]), ([P D J L,P D E F,P R S T,P J L O],[k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k L T Q,k M B S,k F F D,k A A L,k F F T,k D A M,k L G T,k D E J,k F Q S,k G D D,k G G J,k G J J,k G K I,k G K Q,k D A L,k D D Q,k D E I,k A F A,k J A S,k J Q L,k J R B,k K K A,k L A F,k J L F,k A F B,k B A L,k D O L,k E A I,k B I G,k E J D,k E O A,k G F J,k B A K,k A D L,k I G E,k B I F,k J O E,k D K A,k F O E,k D S Q,k F J F,k I E T,k K D B,k J O Q,k L J Q,k L J T,k E S B,k E S D,k K A I,k L B S,k L E Q,k L J D,k L M J,k E S F,k J I Q,k L J S,k E Q G,k K A D,k E A E,k F I G,k L M O,k K T Q]),
  ([P F J L,P A B D,P D F G,P B D J,N G I O,P J L O,N D I O],[k K T Q,k J Q F,k F I G,k A G R]), ([N K M O,P J L O,P R S T],[k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k L T Q,k M B S,k E S Q,k F B E,k F F D,k A A L,k F F T,k D A M,k F Q S,k G G J,k G J J,k G K I,k G K Q,k G K S,k I I D,k J Q L,k K K A,k L A F,k L I D,k E A I,k B I G,k E J D,k B I F,k D S Q,k J O Q,k E S D,k K G G,k D S F,k M B T,k E B A,k J J J,k J J L,k D I T,k I E T,k M D A,k E J R,k E O L,k G S T,k J D O,k J M O,k F J F,k L D O,k L J Q,k L J T,k E A E,k L M J,k K A G,k E Q G]),
  ([P D E F,N D J L,P J L O,N B D F,P R S T],[k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M B S,k M D B,k F F D,k A A L,k F D D,k F F T,k B A Q,k D A M,k F Q S,k G G J,k G K I,k G K Q,k B A R,k G K S,k L A F,k L A O,k L I D,k E A I,k J E A,k E O A,k D T Q,k E M D,k J J J,k E O T,k J Q F,k J J O,k K T T,k E O L,k D J I,k G D E,k J O G,k I E T,k L J Q,k L J T,k L D O,k L M J,k E A E,k E Q G,k K A G]), ([P B D J,N B D F,P R S T,P J L O],[k A A E,k A A G,k A A J,k A A M,k A A O,k L T Q,k M B S,k M D B,k F F D,k A A L,k A F S,k D A M,k F Q S,k G D D,k G K Q,k G K S,k I I D,k J A S,k J B J,k J B T,k L I D,k M D D,k A I F,k E M D,k D I O,k D S F,k I A E,k I F A,k K G G,k E B G,k J L G,k K B D,k F J F,k F B I,k L J Q,k L M J]),
  ([N B D J,P J L O,P R S T],[k A A E,k A A G,k A A J,k A A M,k A A O,k L T Q,k M B S,k M D B,k F F D,k A A L,k F D D,k F Q S,k G D D,k G G J,k G J J,k G K Q,k J D G,k J Q L,k J R A,k K K K,k L I D,k A I T,k E A I,k D K A,k D S Q,k E B A,k E B G,k I E T,k J O Q,k J L F,k M B T,k E S D,k F J F,k D S F,k L J Q,k L J T,k K G G,k L M J,k K A J,k F B I]), ([P J L O,P R S T],[k A A A,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k L T Q,k M B S,k M D B,k M D F,k F F D,k A A L,k F D D,k F F T,k M D E,k D E J,k G D D,k G K I,k G K Q,k G B R,k A F K,k D E I,k J A S,k J B T,k L A F,k L I D,k A I O,k B A Q,k I K Q,k E J D,k E O A,k E M B,k E M D,k F T L,k E K D,k J A G,k K D B,k K T T,k B M J,k F I G,k F S I,k L J D,k D I T,k L J Q,k L J T,k J I S,k L M J,k L B O,k E S S]),
  ([P B D J,P D E K,N D F J,P J K R,N B I O,P B D F,P E K M,N A I O,N F I R,N G I R,N E G J,P E K Q,N M R S,N M O S,P B J L,P D J M],[k A A A,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A J A,k A J G,k J A T,k F F E,k F G F,k J S I,k D I G,k L K M,k B I G,k E Q K,k E Q L,k F F T,k D F L,k E S G,k J B D,k D I D,k I F D,k A F B,k B I F,k J A R,k L L R,k D F M,k J S A,k A Q G,k A S S,k E R E,k E R B,k L F I,k L J D,k J I I,k J I R,k J A K,k L B G,k L B I,k L E D,k A R T,k D O E,k E J D,k D J L,k I E B,k J A O,k F A D]), ([N A B D,N M R S,P B D F,P R S T],[k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L T K,k M B E,k M D G,k F F D,k F G F,k D I F,k A A L,k D G D,k F D D,k F F T,k D I Q,k D I S,k D I T,k E F I,k E M G,k F A S,k D I D,k D E D,k D E J,k F Q S,k G D D,k G G J,k G K I,k G K Q,k L K S,k F D E,k L L L,k L L O,k B D K,k D E E,k D E I,k A K S,k B Q Q,k B T O,k J O O,k D G L,k E S S,k F B I,k A K R,k B D B,k D G K,k J I F,k J I M,k I S A,k I Q J,k J G E,k E S A,k F S L,k G F J,k D Q Q,k E Q L,k L L M,k E S T,k J R O,k M D I,k D K A,k A S T,k B A K,k L B I,k B B D,k J A K,k J Q R,k J I J,k L F I,k E R I,k J S A,k I A I,k J B D])
]
private def rsT8 : List (List Lit × List Cid) := [
  ([N E G J,N M R S,P B D F,P R S T],[k A A A,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L T K,k M D G,k M D J,k F F D,k F G F,k B I G,k E Q L,k E Q M,k A A L,k F F T,k E S E,k F A S,k A A T,k D I D,k B I F,k L K L,k L K M,k F Q S,k G K I,k G K Q,k L L O,k F I O,k D S Q,k A F B,k A F D,k I E S,k B Q K,k E J S,k I D M,k L O O,k I E M,k J E T,k E K I,k E K L,k F I K,k F I M,k I F K,k B S D,k L G O,k L G J,k J T J,k J T Q,k E R B,k E D S,k E S J,k J T L,k I R M,k E A I,k L A A,k L F I,k I D O,k F I G,k E L G,k J E R,k L A K]), ([N M R S,P B D F,P R S T],[k A A F,k A A J,k A A K,k A A M,k A A O,k L T K,k M B E,k M D G,k M D J,k M D K,k D I F,k A A L,k F D D,k F F T,k A F K,k E M G,k A A T,k D E D,k D E J,k F Q S,k G G J,k G J J,k G K I,k L K S,k L L L,k A A S,k D E E,k D E I,k I E S,k D S O,k A F D,k D G L,k A F B,k B D B,k B Q K,k I E M,k D G K,k I D Q,k J G E,k K E R,k E K L,k F D F,k D S J,k A L J,k B T E,k A D I,k F I M,k F O E,k L G O,k K D D,k B T G,k J T M,k B G S,k E A T,k D T D,k L L M,k A M L,k F E G,k K K S]),
  ([P E G J,P A B D,P B D F,P R S T],[k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A A T,k L O S,k M B E,k M D G,k M D L,k F F D,k A A L,k F D D,k F F T,k A F F,k E M G,k G M F,k D E D,k F Q S,k G D D,k G G J,k G J J,k G K I,k A B F,k D E F,k D E E,k I E S,k D S O,k F Q R,k A F B,k A K R,k B D B,k B Q K,k I E M,k I D M,k I D Q,k I Q Q,k J G E,k K E R,k E K K,k A F L,k D S J,k A L J,k I G L,k E A I,k F I M,k L G M,k B T F,k J R J,k K K Q,k F D O,k F E G,k K M A,k L L M,k D S S,k E A T,k J F S,k J I L,k J M L,k J T I,k L G K,k E S A,k L M E]), ([P F L M,P A B D,P R S T,P B D F],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L O S,k M D G,k F I Q,k M D L,k M D M,k F F D,k A A L,k F F T,k E S E,k E K J,k G K M,k B I G,k F Q S,k G K I,k G K Q,k L L O,k B S Q,k D G T,k B I F,k I I B,k B Q I,k L A A,k E Q R,k F I S,k D S Q,k F I G,k J E T,k E J D,k J E R,k F I M,k L A G,k L A K,k L G K,k L G M,k E L G,k L L T,k I D K,k E R B,k E A I,k J T G]),
  ([P A B D,P B D F,P R S T],[k A A A,k A A F,k A A J,k A A K,k A A M,k A A O,k M D G,k M D L,k M D M,k M D O,k A A L,k F F T,k E Q M,k F Q S,k G K I,k G K Q,k L L O,k L K M,k E Q R,k A F B,k B Q K,k B T L,k I D M,k E K G,k G M D,k E T D,k K T J,k F I G,k E J D]), ([P B D F,P R S T],[k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L T K,k M B E,k M D G,k M D L,k M D Q,k F F D,k A A L,k D F S,k F F T,k E F I,k E M G,k D I Q,k D I T,k D J B,k D E D,k G D D,k G G J,k F F O,k B D K,k G E J,k D E E,k B M D,k B D B,k J G E,k D Q Q,k E Q L,k L L M,k E S T,k B L Q,k J J D,k G M D,k D G S,k J S A,k J B D,k A J A,k I A I,k D K A,k E R I,k B A K,k J Q R,k B B D]),
  ([N A B D,P R S T],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L T Q,k M B S,k M D G,k M D R,k F F D,k F G F,k A A L,k D G D,k F F T,k D I O,k D I S,k D I T,k B T T,k E F I,k E S E,k F A S,k A B A,k D J E,k D J G,k D I D,k D E D,k D E J,k F Q S,k G D D,k G G J,k G K Q,k F D E,k L L O,k D E E,k D E I,k J Q E,k A F B,k A K R,k B D B,k B T L,k D L K,k J G B,k J G I,k J F G,k D Q I,k E O K,k E O O,k E O A,k G F J,k L L M,k J B R,k G M G,k I E E,k E S T,k E S G,k I Q M,k F A D,k B A K,k J A O,k D K A,k J I R,k A J A,k L J D,k J B D,k J S A]), ([N D G L,P F K Q,P R S T,P D E O,P D G I],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L T Q,k M B S,k M D G,k M D R,k M D S,k B A E,k F F D,k F G F,k A A L,k F F T,k B A R,k B T T,k F A S,k E L S,k F Q S,k G D D,k L L O,k E A I,k A K R,k A G F,k F J F,k I E T,k I Q S,k L J T,k A O O,k B M L,k D D F,k D T Q,k K L E,k K A F,k D S F,k J G A,k E O O,k E O S,k J I T,k J O A,k L J R,k L L T]),
  ([P D F G,N E F J,P R S T,P D G O,N E J K,N G L M,N A D G,P E J M],[k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M B S,k M D G,k M D S,k F G F,k D O L,k A A L,k D G D,k F F T,k E S E,k D I D,k A R M,k D E D,k D E J,k F Q S,k G G J,k E R T,k D E E,k D E I,k J Q E,k A F B,k B D B,k D Q I,k E B S,k J G I,k E O A,k G M Q,k I E E,k D L A,k F A B,k F A D,k I L J,k B B J,k F J M,k I F B,k K D I,k I R A]), ([P D F J,N D F G,P E J M,N E J K,P G K Q,P B E G,P R S T],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M D G,k M D R,k M D S,k F F D,k F G F,k A A L,k F F T,k E M G,k E S E,k D T G,k D I D,k D E D,k D E J,k F Q S,k G G J,k A T B,k L B G,k D E E,k D E I,k J Q K,k A T T,k I G B,k B D B,k L B E,k A T S,k G M L,k I F B,k D L A,k I L J,k I R A,k F J M,k K D I]),
  ([P L M Q,P F L O,P E J M,N E J K,P R S T,P B E G,N D F G],[k A A F,k A A J,k A A K,k A A M,k A A O,k M D G,k M D R,k M D S,k A A L,k F F T,k E S E,k D E D,k D E J,k F Q S,k G G J,k G K I,k D E E,k D E I,k D T O,k B D B,k G E T,k L F I,k E A B,k A T T,k I G B,k A T S,k G M L,k I F B,k D L A,k I L J,k I R A,k F J M,k K D I]), ([N D F G,P B E G,N G L M,P E J M,N E J K,P R S T,P G K R,P G K Q],[k A A G,k A A J,k A A K,k A A M,k L T Q,k M D R,k M E B,k F E J,k A A L,k D S Q,k D T G,k G G J,k A L M,k L E E,k J O J,k M E D,k E Q D,k E R I,k J Q K,k I L B]),
  ([N E G J,P R S T],[k A A A,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L T Q,k M B S,k M D G,k M D S,k F F D,k F G F,k B I G,k D Q Q,k E D F,k E Q L,k E Q M,k A A L,k F F T,k E M G,k E S E,k F A S,k D I D,k L L Q,k B I F,k L L M,k G L G,k L K M,k D E J,k F Q S,k G G J,k G K Q,k L L O,k D S Q,k E R E,k F B J,k E R G,k D E I,k A F B,k B D B,k B T L,k E Q R,k A Q I,k I D Q,k I E A,k J F G,k J O T,k E B E,k A Q R,k M D T,k I D O,k J Q R,k E A I,k B A T,k I E D,k J Q M,k E S G,k F A T,k M E E,k M E A,k J G B,k K F R,k D M D,k I B Q,k I D T,k K K T,k K L J,k F O E,k D L A,k J S G,k K D I,k I F B,k I R A]), ([P L M Q,P F J M,P R S T,N F J K,P B F G,P E L O],[k A A F,k A A J,k A A K,k A A M,k A A O,k L T Q,k M B S,k M D G,k M D S,k M E F,k A A L,k F F T,k F A S,k D E D,k D E J,k F Q S,k G G J,k G J J,k D E E,k D E I,k D S O,k B D B,k G E B,k J G E,k K R K,k D T A,k A R J,k I F T,k A R I,k G M K,k I F B,k D L K,k I L K,k I R B,k F J M,k K D I]),
  ([P D F G,P R S T],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k L T Q,k M B S,k M D G,k M E F,k F F D,k F G F,k A A L,k B T T,k B I L,k D I D,k D E D,k G G J,k G J J,k D E E,k K K F,k B D B,k J G E,k J G I,k J G J,k A K T,k D S J,k E E G,k E T G,k L O A,k B M L,k D S F,k L L M,k F A T,k E T T,k F B J,k K L M,k M E G,k F A B,k K L J,k I K S,k J O T]), ([P G K Q,N L M Q,P R S T],[k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k L T Q,k M B S,k M D G,k M D R,k M E F,k M E I,k F D R,k D G Q,k F F D,k A A L,k D G D,k E M G,k B I L,k D T G,k F Q S,k G G J,k G J J,k G K I,k D B Q,k L B E,k L B G,k K K F,k K J I,k J Q K,k B Q I,k E F F,k D S D,k A T B,k I L E,k I L F,k J F Q,k K E R,k D T Q,k D L Q,k E F A,k D S J,k G K J,k K L K,k E F E,k J O T,k I B I,k F M B,k I F Q,k L G O,k K M D])
]
private def rsT9 : List (List Lit × List Cid) := [
  ([N L M Q,P R S T],[k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k L T Q,k M B S,k M D G,k M D R,k M E I,k M E J,k F F D,k A A L,k F A S,k D T F,k D A D,k F E G,k D E D,k G G J,k G J J,k F D O,k L L M,k D E E,k E E T,k B D B,k B J S,k I L E,k K F F,k J Q K,k D S D,k E Q D,k J G B,k J O J,k E O K,k L E K,k J G K,k D T S]), ([N G K Q,N D I O,P D E F,P E G K,N F L M,N B D F,N B D J,N J L O],[k A A B,k A A F,k A A G,k A A K,k A A M,k A A O,k F E G,k F A S,k D A D,k A A L,k F D D,k L L M,k F D O,k D E D,k E A T,k D E E,k J R A,k B D B,k F E D,k J G B,k K F O,k E O K,k J O J,k J G K,k L E K,k D T S]),
  ([P R S T],[k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k L T Q,k M B S,k M D G,k M D R,k M D S,k M E F,k M E I,k M E K,k F G F,k A A L,k F F T,k E M G,k D T F,k D T G,k D T J,k D I D,k D E D,k D E J,k F Q S,k G G J,k G J J,k G K I,k D E E,k D E I,k D T O,k A F B,k B D B,k B J S,k G E T,k I D Q,k J G E,k K F F,k L F A,k L F I,k D S J,k D S D,k M E L,k D B K,k L B G,k K F O,k J O J]), ([N J K Q,P G K Q],[k A A M,k D A E,k D A F]),
  ([P F G K,P D E F,N D I O,P G L O,N J L M,N F L M,P J L O,P G K M,N B D F],[k A A A,k A A J,k A A M,k A A O,k B O G,k K T M,k M B L,k A F J,k B M M,k A A L,k F D D,k B O L,k J Q F,k D S J,k K T O,k J O L,k D T L,k E D J,k G E S,k I I S,k L A F,k E Q O]), ([N G J L,N F G L,N D I J,P D E F,N J L M],[k D A J,k E T J,k D A G,k J D Q,k E O E]),
  ([N D F K,P G J O,N F J O,P D G I,P B D G,N B D F],[k A A F,k A A J,k M E M,k D J I,k E A A,k F G D,k F J E,k L D K,k L J I]), ([P D E F,P G L O,P L M Q,N B D F,N D I O,P J L O,N F L M,P G K M],[k A A A,k A A B,k A A D,k A A F,k A A J,k A A M,k A A O,k D D I,k A A L,k F F T,k D D R,k J Q S,k D E J,k G L K,k D D Q,k D E I,k M E Q,k B D B,k B M L,k D T G,k D T Q,k J Q B,k J Q F,k M E R,k E O L,k D A K,k J Q L,k J D O,k J O G,k D O L,k E A I,k J E A,k F M R,k M E S,k E O T,k L J D,k J J F,k J J A,k G D A,k J A O,k I B D,k F L Q]),
  ([N E F K,P D F K,N D E F],[k A M A,k A M B]), ([P E G J,P B D J,P J L O,P D F Q,P M Q T,P L M Q,N E G K,P G J L],[k A A F,k A A J,k A A M,k M E M,k G A J,k G I M,k K K A,k A A L,k F B O,k L M I,k D K Q,k L M G,k K S L,k G I O,k F K R,k K A L,k I T F]),
  ([P E F Q,P A B D,N D I O,P J L O,N E J K,P D E G,N J L R,N G I R],[k A A F,k M E M,k F B O,k K M L,k K O D,k F G L,k J O Q,k D S Q]), ([P A B D,P D G I,N A I J,N D E F,N D I O,N E J K,P G J L,P L M Q,P D F K,N G L M,P J L O,P G L O],[k A A F,k A A J,k A A M,k A A O,k M E M,k J Q L,k A A L,k F F T,k E A I,k G F I,k G K R,k F J D,k F J E,k F J I,k G Q A,k J J A,k F O Q,k F B G,k K K A,k L M I,k E G M,k L J G,k M F D,k D S I,k F G L,k G T A,k K I F,k E I F]),
  ([N E F Q,P D F Q,N D E F],[k A M M,k A M O]), ([N J L R,P E G I,P J L O,P G J L,N E G K,N D I O,P B D J,P E F Q,P D F Q],[k A A F,k A A J,k A A M,k M E M,k B I F,k A A L,k F B O,k K A L,k K O D,k I T F,k J A S,k J O Q,k F L Q,k D M L,k G O K,k E G M,k G A J,k K K A,k D K Q,k A Q A,k F K Q,k J S L]),
  ([N M Q T,N G I R,N D G J,P D F K,N F J M],[k A A F,k A A O,k F B A,k F B G,k F F T,k J I O,k L J B]), ([P D G I,N E G K,P J L O,P L M Q,P G J L,P D F K,N F J M,N D I O,N D E F,P E F J,N G L M,P G L O,N B D F,N A I J],[k A A A,k A A F,k A A M,k M E M,k J Q L,k B I F,k F B O,k B A L,k D O L,k E K Q,k M F E,k B A K,k L L A,k D I O,k D J K,k D K A,k F M R,k M F F,k M F I,k K M L,k L M I,k M F B,k M F G,k E G M,k L J G,k F R L])
]
private def rsT10 : List (List Lit × List Cid) := [
  ([P E G I,P D E G,N D G I],[k A M R,k A M Q]), ([P A B D,P J L R,P L R S,N J L M,P B D G,P O R T,N D G I,P K M O,N A G J],[k A A D,k A A J,k A A M,k A A O,k I A E,k A A L,k E B G,k J L G,k F Q F,k L K A,k G S I,k F J K,k E B A,k K E D]),
  ([P J L R,P E F Q,P O R T,P L R S,N J L M,N D L M,N B D F,N D E F,P B D G,N D G I,P K M O,N E J K,P G J L],[k A A A,k A A B,k A A D,k A A F,k A A M,k A A O,k M E M,k F Q G,k G B L,k G I O,k D D I,k A A L,k F B O,k M F L,k D L Q,k E G M,k L K T,k D I O,k D J K,k M F K,k I K O,k J T T,k E I O,k F L I,k K I I,k I J L,k L K A,k E I F,k F R R,k K R T]), ([N A B D,N B G O,P J L O,N J L R,N D J K,N B D F],[k A A F,k M E M,k D K A,k D J K,k F B O,k I T R,k K A L]),
  ([N E G I,P B D E,P K M O,P J L O,N J L R,N D J K,N B D F,N A I J,P O R T,P E F Q],[k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k M E M,k B I A,k D Q O,k E G L,k F F D,k A A L,k F B O,k B I G,k K M L,k K O D,k B I F,k B T Q,k F S A,k K I F,k F O M,k D M L,k F Q F,k G B I,k L K A,k K J F,k D L O,k F M F,k F L K,k K R S,k M F O,k G Q G,k G S I,k J K G,k E B A]), ([P E F Q,N E G K,N B D F,P G J L,P J L O,N D G I,P K M O,N A I J,P O R T,N D I O,P L R S,N J L M,N D L M,N D E F],[k A A D,k A A F,k A A J,k A A M,k A A O,k M E M,k B A F,k E A G,k B I F,k A A L,k F D D,k F B O,k M F M,k J O D,k K O D,k J M Q,k D S Q,k M F Q,k G I J,k M F K,k J L F,k J L G,k E G M,k K A L,k E B G,k F O L,k D J K,k G T T]),
  ([P E G I,N E I Q,P G J L,P J L O,N D G I],[k A A J,k A A M,k M F K,k A A L,k E G M,k G I J,k K K A,k E K M,k B K E]), ([N E G K,N G L M,P G J L,N A I J,N B D F,N D E F,P E F I,N D I O,P L M Q,P J L O,P D F K,N F J M,P E F J,P G L O],[k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k D B R,k M F J,k A A L,k F F T,k B A F,k G K R,k B B K,k B B L,k J J A,k B B I,k F B E,k F B G,k L M F,k L M I,k M F R,k B F Q,k D S I,k M F F,k M F S,k D J K,k E G L,k G T A,k F G O,k E I F,k K R S,k K I F,k F Q F,k G Q G,k G S I,k J K G,k E B A]),
  ([P A B D,N G I O,P J L O,N J L M,N A E I,N E I J,P B D G],[k G R Q,k G Q A,k E B A,k J L F]), ([N G L M,P D F K,P G J L,P L M Q,N B D F,P G K Q,N D E F,P E F I,N D I O,N F J M,P E F J],[k A A A,k A A D,k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k M E O,k B T J,k A A L,k F F T,k F B O,k F G D,k G K R,k F Q K,k G J A,k L I T,k L L M,k J Q L,k M F T,k B A L,k E A I,k B I B,k B I G,k K R L,k B A K,k G I J,k K K A,k F O Q,k G A O,k M G A,k D K T,k D J K,k D K A,k F K Q,k I T D,k I T F,k J J A,k K A L,k F B G,k G I O,k L M I]),
  ([N A B D,N D G I,N D E F,P B D G,N B D F,N E J K,P G J L,P L M Q,P D F K,P J M O,N B G O,P J L O,N D J K],[k A A F,k A A G,k A A K,k A A O,k M E M,k D J K,k D K A,k M F O,k F F T,k M F F,k I T R,k I T S,k G K R,k B D R,k J J O,k F B E,k F B G,k L M F,k L M I,k M F M]), ([N D J L,N D G I,P D K M,P A B D,N J L M,P D F K],[k A A D,k A A G,k A A J,k A A M,k E B A,k J J O,k A A L,k G S I,k F B E,k F Q F,k J L G]),
  ([P F K M,P D F K,P L M Q,N D G I,N D I L,N F L M],[k A A F,k A A O,k J J F,k B S G,k F F T,k J F I,k G K O]), ([P D F K,P G J L,P L M Q,N B D F,N D I O,N F L M,P G K Q],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k M E O,k D A A,k A A L,k D B M,k F D D,k F F T,k D I M,k F F B,k F G D,k D D L,k D E J,k K T O,k G K R,k D I L,k F Q K,k L I T,k L L M,k L K O,k D E I,k D T L,k F G A,k D F A,k J Q L,k M E T,k B D B,k G E S,k B A L,k D O L,k E A I,k A F I,k E F Q,k L A F,k B A K,k E B K,k A S S,k L M L,k J Q G,k M G B,k F Q I,k G B M,k G I Q,k L J D,k L J E,k L J L,k A E S,k A K J,k B I L,k B I S,k F M R,k D L Q,k E D F,k B I F,k M G F,k F L K,k F B E,k F B G,k M G D,k L K E,k L M F,k L M I,k F J J,k I A E,k K D A,k E B G,k M F R,k J L G,k M G E,k D K O,k D S I,k F Q F,k F K I,k G Q G,k K R S,k J K G]),
  ([P D G I,P A B D,N D E F,P F K L,P J L O,P G J L,P J L R,P E F L,P F L O,P B D G],[k A A A,k A A B,k A A J,k A A M,k M E M,k F J B,k F J E,k G Q A,k D E M,k A A L,k K I D,k L J G,k G L D,k F O Q,k F F Q,k K K A,k D G A,k E G M,k K J R,k F G L,k D S F]), ([N B D E,P F K M,P J L O,N J L M,N D I O,N E J K,N D E F],[k D S Q,k D S F,k J O Q,k K G G])
]
private def rsT11 : List (List Lit × List Cid) := [
  ([P G J L,P G K Q,N B D F,P L M Q,N F L M,N D I O],[k A A A,k A A D,k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k M E O,k E A B,k M G G,k B T J,k A A L,k D B M,k F D D,k F F T,k F G D,k A T O,k D J I,k D T T,k E A A,k K T O,k G K R,k L I T,k L L M,k L E M,k D T L,k J Q L,k M E T,k G E S,k E A I,k E G E,k L A F,k B M M,k B M L,k D T Q,k J Q F,k L D B,k M G I,k J L E,k F Q F,k G I J,k B I B,k E G L,k B I F,k M G J,k F G O,k G Q G,k K R S,k J K B]), ([P D E I,P E J O,P F G J,N B D F,P G K Q,N D I O,P E F R,P B D E,P A B D],[k A A F,k A A J,k M E M,k F G S,k F G T,k F G D,k B F R,k K S J,k L E T,k L I M,k D T G,k J Q A]),
  ([P A B D,P B D E,P E F O,P D F I,P G K Q,N B D F,P F G J,N D I O,P E F L,P J L R,N J L M,N G L M,P D G J],[k A A A,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k M E O,k F G F,k D F I,k A A L,k D B M,k F G D,k D I D,k D E J,k G E S,k D B B,k F Q K,k G J A,k L I T,k D E I,k G T A,k G T D,k E I F,k E A M,k B L B,k B L E,k B L D,k B G R,k M G L,k J D L,k J K E,k D T G,k L A I,k L B A,k L E T,k F F K,k K D J,k K T B,k F I F]), ([P B D E,P G K Q,P L M Q,P F G J,N G L M,N D I O,N B D F,P D F I,P E F L,P J L R,P D G J,P E G J],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k M E O,k D D I,k D F I,k A A L,k F F T,k F B O,k F G D,k D D R,k J Q S,k D E J,k G L K,k G B S,k G J A,k L I T,k D E I,k I K A,k E G R,k B J F,k B J E,k B G M,k M G M,k D J E,k D J I,k D J K,k D J R,k J D L,k J Q A,k J Q B,k K B M,k A F O,k F R T,k L I M,k D R K,k K R J,k G Q L,k G R B,k A O G,k F T R,k F L Q,k A O E,k B E A,k J B I,k D J L,k J J O,k D K Q,k J A O,k F B G,k K A E,k L M F,k L M I,k L L I,k K S G,k F K L]),
  ([P G K Q,N F L M,P L M Q,N B D F,N D I O],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k M E O,k M G K,k D D I,k A A L,k D B M,k F D D,k F F T,k F B O,k F G D,k F D K,k K T O,k G L K,k F Q K,k G G A,k G J A,k L I F,k L I T,k D D R,k D T L,k D A J,k E K R,k E Q O,k E T J,k M E T,k D A G,k E G E,k M G O,k D I O,k D S D,k D S I,k D S M,k G T D,k G E A,k E A M,k K J G,k K J J,k L I M,k E E J,k I I R,k I J B,k G E D,k J O Q,k M G J,k K G I,k F B G,k D S J,k L M F,k L M I,k J O L,k L L I,k K M O,k F J O,k K E J]), ([P D E G,P J L O,P A B D,P E F K,N D J K,N J L M,N G M Q,P F G J,N B D F,N K L R,N D I O,N E I O,P E G K,N A I J],[k A A F,k A A G,k A A K,k A A M,k M E M,k A O F,k D S A,k F G F,k B I G,k F B O,k F E Q,k A L T,k D D R,k J Q S,k D I D,k G T J,k D D Q,k B D B,k J G F,k F D T,k J O R,k J Q I,k K Q D,k L D Q,k D M F,k D T K,k J D Q,k E B O,k E O G,k I K G,k J J M,k F J Q]),
  ([P D E F,N D E G,N D I O,P E F K,N B D F],[k A A A,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k A K T,k J O I,k D G D,k F E Q,k D T K,k F D E,k L D S,k G L D]), ([P J L R,P F G K,N B D E,N D I O,N G M Q,N J L M,N E I L,P E F K,N B D F,P A B D,N D J K,N E I O,P E G K,N A I J,P D E J,P L R S],[k A A A,k A A B,k A A F,k A A G,k A A K,k A A M,k M E M,k G E F,k G L B,k F G F,k D F I,k B M M,k F E Q,k D I D,k M G R,k D S L,k M G S,k K Q E,k D S D,k K F G,k K G F,k F D T,k E E L,k J O R,k I K E]),
  ([N D E F,N J L R,P D E J,N D I O,P F G J,N E I L,N B D E],[k A A F,k A A K,k M E M,k D S D,k D S I,k F B O,k K F F,k K O D,k F D K,k J O Q]), ([N G K M,P E F K,P A B D,N D J K,N J L M,N G M Q,N B D F,N D I O,N E I O,N A I J,P E F J,P D E J,N E I L,N B D E,P L R S],[k A A A,k A A B,k A A F,k A A G,k A A K,k A A O,k G L B,k K F I,k F G F,k E R R,k E R D,k E T S,k D I D,k B D B,k B M K,k M G T,k M I A,k J G B,k M G S,k F A R,k M G R]),
  ([N F K M,N E I O,N D I O,P L M Q,P A B D,N G K Q,N B D F,N E I L,N B D E,N E I K],[k A A A,k A A B,k A A F,k A A G,k A A K,k A A M,k A A O,k M E M,k D T T,k D D I,k F E G,k F B E,k D B L,k E O T,k F B F,k F B G,k F D D,k D B T,k B F K,k G L K,k L M I,k B R F,k F Q J,k J R A,k K K K,k D D A,k B F T,k D S Q,k M I B,k J Q Q,k K K E,k E A L,k G T D,k E K O,k E K R,k J E A,k L L M,k D A M,k M F T,k D A L]), ([P J L O,P B F G,N J L M,N B D E,N D I O,P D G J,P E J L],[k J Q L,k J O Q,k E T J,k I I R]),
  ([N J L O,P D E F,N G K Q,N F L M,N B D F,N D I O],[k A A B,k A A F,k A A K,k A A M,k A F J,k F E G,k F A S,k F D K,k A A L,k L L M,k D E D,k E Q L,k D E E,k B D B,k J G B,k J G E,k E O K,k D S J,k J G K,k M E L,k A G R]), ([N J L M,P G L O,N B D F,N D I O,P D E F,P G K M,P J L O,N F J L,N F J M],[k F A Q,k B R L,k M E T]),
  ([P G J L,N B D F,N D I O,P D E F,P J L O],[k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k A F J,k D A M,k J Q L,k F F D,k A A L,k F F T,k F G D,k F G E,k D A L,k B A L,k D O L,k E A I,k D F B,k E L E,k A F M,k A G I,k J E B,k J E D,k B I F,k B M L,k D S Q,k D T Q,k J O Q,k J Q F,k J Q G,k M I G,k D A I,k G K R,k L I D,k E S M,k F F I,k B A G,k F M Q,k F Q F,k J D O,k G S K,k G S L,k B G B,k E O O,k E Q D,k L K B,k L M D,k J O B,k D J J,k I L D,k F J K,k K E A,k K L Q,k K L R,k D L D,k D M R,k I B K,k J M S,k E E D]), ([N E F J,P B D G,P A B D,P D F J,P M Q T,P E K Q,N F J M],[k A A A,k A A F,k A A M,k A A O,k M E M,k E O O,k F D D,k F G D,k L M D,k D D J,k K L Q,k L L G,k K E A,k K E F,k A I M,k F J K,k F J O,k A I S,k B T S,k A I D,k J D K])
]
private def rsT12 : List (List Lit × List Cid) := [
  ([N D G J,N D F K,N B D F,N D I O,P D E F,P A B D,P D F J,P M Q T,N F J M,P D L M,N G J L,P E K L],[k A A D,k A A E,k A A G,k A F J,k E A J,k J F K,k F F D,k D S T,k J L J,k M I J,k J D O,k J O G,k M E S]), ([P E F J,N B E K,P A B D,P M Q T,P D F G,N A I J,N F G M,N F G L,P D E F,P F L M,P D G J,P F L Q,N D I O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k J O G,k B S I,k F F D,k F D D,k F F B,k F G D,k F G E,k B O F,k J Q K,k D D J,k L D M,k J F T,k G F M,k L A B,k G E L,k J D Q,k E B L,k E O G,k G T E,k I I T,k D A R,k L J O,k D L D,k L L G,k K L O,k F J O,k K E E]),
  ([P E K Q,N E F J,P D F J,N D I O,P D F G,N L M Q,N F G M,P F G I,P B E F,P I S T,P A B D,P J R S],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k M E M,k F D R,k F F D,k A A L,k F G D,k D E D,k K L Q,k K R A,k D E E,k K E F,k B D B,k F J O,k J G J,k I I L,k I S B,k E O A,k E O D,k E E D,k J Q A,k K I B,k L I M,k G F E]), ([P F L M,N F G M,N L M Q,N D I O,N A I J,P A B D,N F J L,N F J M,N F G L,P D E F,N B D F,N G J L],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k M E M,k F A Q,k A F J,k D T I,k D T R,k B R E,k D D I,k E M M,k E S M,k F F I,k F F D,k A A L,k D D O,k G G B,k J Q K,k A I A,k A T M,k E A D,k I L D,k E B I,k M I K,k B A B,k M I L,k G F I,k E B S,k E O O,k L A A,k L L G,k L M D,k M I M,k B L O,k D L D,k D T B,k F K B,k J O T,k E O A,k E E D,k G T K,k I B K]),
  ([P G L O,P A B D,N E F K,N A I J,N G J L,P D E F,N D I O,N L M Q,N F J L,N F J M,N B D F,N F I O,P D E G],[k A A E,k A A F,k A A G,k A A K,k M E M,k J O L,k F F D,k F G D,k E R I,k D B S,k J Q R,k L A K,k D T I,k J Q D,k M I O,k E Q D,k J F J,k J O J,k G T D,k L E M,k I L G,k E D A]), ([N G L O,N E G K,N D I O,P G K M,P J L M,N B D F,P D E F],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A K,k M E M,k D D I,k D B D,k F F D,k E R J,k F A E,k L I S,k F E Q,k F G D,k G G B,k J R B,k F G B,k L I T,k B B M,k J G M,k G L M,k E D I,k E O D,k I L B,k J G J,k J Q K,k D T K,k L D T]),
  ([N A B D,P J L M,N D I O,P D E F,N B D F],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k D J T,k A F J,k D J J,k D D I,k F F D,k A A L,k F F T,k E T B,k F G D,k F T G,k D I S,k D J D,k G B T,k J Q K,k J R B,k G L K,k G E E,k B B M,k E Q D,k F B B,k B G B,k J O J,k J G D,k L E M,k E O T,k D Q K,k L E L,k G Q T,k I A G,k F G B,k F L Q,k G L M,k J B D,k K B I]), ([N F L O,P J L M,N D I O,N B D F,P D E F,N G J L,N F J M],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A K,k A A M,k A A O,k M E M,k M I S,k B R M,k D D I,k B T K,k F F D,k A A L,k F F T,k F E Q,k F D B,k F Q L,k L E G,k G L K,k L E F,k B D B,k F B B,k F D R,k D T K,k J G D,k A K T,k J G J,k J G F,k M I Q,k E T S,k M I R]),
  ([P D F G,N E F K,N A I J,N G J L,P D E F,N D I O,N L M Q,N F J L,N F J M,N B D F,N F I O,P A B D,N D F L],[k A A K,k A K T,k A S B,k M I Q,k E L J]), ([P J L M,N B D F,P D E F,N D I O,N G J L,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k A F J,k M I S,k D E T,k D D I,k B T K,k F F D,k A A L,k F F T,k F E Q,k F G D,k D E M,k F D B,k F Q L,k G K B,k G L K,k G L D,k B D B,k D T L,k F B B,k F D R,k G E S,k J G D,k L A Q,k D T R,k J Q G,k M I T,k J O J,k E Q D,k J Q K,k I L F,k M J A,k E F D,k D T G,k D T I,k L A J,k L A K,k D G E,k E F F,k E R I,k F G B,k I L B,k G L M,k L I R,k D L R,k E D I,k J F R,k K E T,k D S L,k G T I,k K Q I,k I B I,k J O T]),
  ([N F J L,P F G Q,N B D F,P L M Q,N D I O,P A B D,N J L M,P D E F,P F G K],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k D T R,k B R O,k E O L,k A F J,k K T M,k D D I,k K T I,k F A S,k B T J,k A A L,k F D D,k F E Q,k A L L,k B R L,k J O G,k D B M,k E R D,k F E D,k F E E,k A S I,k D D R,k J Q S,k F B S,k L E F,k J O Q,k E A B,k L D G,k F Q J,k L M F,k L M I,k A L G,k J O J,k B J M,k K G J,k L L I,k G E A,k E D B,k M I D,k G T E,k I I T,k J Q J,k F J O,k I K F,k K E G,k D K S,k K L T]), ([P D F L,N E F L,N B E G,P F J K,P L M Q,N B D F,N D I O],[k A A G,k A A K,k A A M,k A A O,k D G R,k E Q F,k F D D,k J Q K,k A T T,k M G Q,k A S K,k E D I,k L A O,k K F O,k F E D]),
  ([P E G K,P G K M,P L M Q,N E I L,N E F I,P G K L],[k A A F,k A A O,k K G D,k K E S,k F F T,k G K E]), ([N E G K,P E G L,N D I O,N B E G,N B D E],[k A A F,k A A K,k M E M,k E D I,k D S J,k F G D,k J O L,k L I T]),
  ([P G K M,N E I L,P L M Q,N E F I,P E G K,N G L M],[k M J F,k D B B]), ([N D F G,P A B D,N D I O,P D E F,P J L O,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k A F J,k A G I,k D T G,k D T K,k M I I,k F F D,k A A L,k F D D,k F F T,k F E Q,k E A I,k B T K,k D F B,k D E J,k L E F,k F D B,k J Q M,k M J B,k D E I,k J O J,k D A G,k E Q O,k F D G,k K F E,k M J D,k D S M,k J Q F,k J O M,k D T Q,k I I S,k E D J,k M J E,k M J G,k E A B,k L F I,k G D I,k M J I,k F E D,k G J T,k L A O,k D T L,k G E S])
]
private def rsT13 : List (List Lit × List Cid) := [
  ([P A B D,N B D F,N D I O,P D E F,P J L O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k M E M,k A F J,k M I I,k M J J,k D D I,k F F D,k A A L,k F G D,k B T K,k A K T,k D D G,k D D R,k J Q S,k D F B,k F D B,k D D T,k M J B,k B D B,k B D G,k E K R,k E T J,k F D G,k M E R,k A M S,k J D Q,k J Q B,k A O S,k L I T,k G E A,k J G G,k J O M,k E O D,k M I D,k A S A,k J J S,k J Q J,k F E D]), ([N B D F,P D E F,N D I O,P J L O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k M I I,k M J K,k D D I,k F F D,k F G F,k A A L,k F E Q,k B T K,k D J E,k D J G,k D J I,k D J J,k M I S,k J Q S,k D I D,k F D B,k J Q F,k J Q K,k E T J,k F D G,k M E R,k B D B,k E O L,k J D Q,k M G Q,k J Q B,k D B L,k E O D,k D D B,k E O G,k J G J,k F E M,k J J M,k F D T,k G L B,k G B Q,k J Q I,k J Q T,k L D Q,k D K A,k D Q G,k J A S,k G Q T,k F L Q]),
  ([P D F K,P D F J,N B I J,N D F G,N K L R,P D K L,P K L O,N D I O,P B D F],[k A A F,k A A J,k A A M,k M E M,k J Q I,k A G S,k A A L,k F E Q,k J B A,k L D Q,k F L Q,k D O B,k G Q R]), ([N F J L,P K L O,P D F L,P B D F,N D F G,N K L R,N D I O,P K M O,N A B D,P D E F,N J L M],[k A A A,k A A B,k A A E,k A A F,k A A J,k A A K,k A A M,k M E M,k A T G,k E O L,k G B Q,k A A L,k E T B,k F F Q,k I J T,k F S R,k D I T,k D J D,k B T B,k J O R,k K B E,k J T K,k D R F,k M J M,k A L T,k A T Q,k A E F,k B S J,k G Q T,k J A K,k F L Q]),
  ([P F J L,P D F L,P L M Q,P D E F,N F L R,N D I O,P J L O,P B D J,N F J K,P E G K],[k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k A T E,k B R S,k J Q F,k B T B,k A A L,k F F T,k F E Q,k J A S,k B R R,k D O E,k J D S,k B Q R,k D E D,k F L Q,k J O J,k B Q O,k I B B,k K L T,k G D A,k D M J,k E O J,k G O J]), ([P D F L,N A B D,P E G K,P D E F,N D F G,N D I O,P K M O,P L M Q,P J L O,P L R S],[k A A A,k A A B,k A A F,k A A G,k A A K,k A A M,k A A O,k D J E,k D J T,k D D I,k G L B,k F G F,k A A L,k F D D,k F F T,k F S R,k D I D,k D E D,k G B R,k J R A,k G L K,k B Q M,k F T J,k D K A,k B Q S,k L A O,k M J Q,k E O L,k M J O,k I J T,k F D T,k D I Q,k J G F]),
  ([N F L R,N A B I,P D E F,P G K L,P E G K,N D E G,N E F L],[k A A F,k A A K,k A A M,k M E M,k B T B,k A A L,k F E Q,k B Q R,k D E D,k K L T,k B Q O,k D M J,k K E S,k G O J]), ([P E F I,N I L M,P J L O,P F J L,P L R S,N D E G,P B D E,P D E F,N A B I,N E F L],[k A A F,k A A M,k A A O,k M E M,k F R E,k G O J,k B F L,k F D D,k F E Q,k L F S,k D M J,k K G E,k K O E,k D M L,k F S A]),
  ([N A B I,P F J L,P B D J,P J L O,N A B D,P D E F,P D G J,N F I J,P O R T,P F L O,P L R S,N D E G,N E F L,P G K L,P E G K,P L M Q,P A G K],[k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k D I Q,k M J S,k I B F,k A A L,k F F T,k F E Q,k D E D,k G D A,k G K K,k M J T,k E O J,k B Q I,k B Q L,k G B D,k L G Q,k B Q R,k D L J,k I J I,k I J J,k F R K,k F L F,k E I F,k D J Q,k I T J,k K R R,k K A M]), ([N K L O,N A B D,P D E F,P O R T,P K M O,P E G K,P L R S,P D G K,P J L O,P B D J,P F L O,N E F L,P L M Q,P A G K,N D I L],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k D D I,k E L S,k E S O,k F E A,k B A L,k A A L,k F D D,k F F T,k F E Q,k J G F,k D E B,k G B R,k G J T,k G L K,k D I Q,k I J T,k E O L,k M K A,k F L O,k F L Q,k I Q G,k I Q M,k J A S,k E I O,k D J Q,k K A M,k L F S,k F R E,k K E S,k K G S,k G B D,k L G Q,k I J I,k F R K,k E I F,k K R R]),
  ([P E J L,N D J L,P D E F,P L R S,P L R T,P F J L,P B D E,N A B D,P D G K,N E J K,N B I O,P J L O],[k A A F,k M E M,k A F J,k J B J,k F E Q,k A F G,k D L A,k I K L,k D J Q,k K A M,k K R R,k L G R,k F K F]), ([N B I O,P B D E,N A B D,P I S T,P D G K,P K M O,P L R S,N J L M,P D E F,P L R T,P J L O,P B D J],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k J A A,k J A S,k D D I,k F G F,k A A L,k F D D,k F E Q,k E M B,k J J Q,k B B O,k J D E,k D I D,k G J T,k K I T,k L K G,k D R T,k E R D,k F E E,k I J T,k A K R,k L M F,k E O L,k I Q E,k J B Q,k M K D,k E Q E,k E I F,k M K B,k I J I,k G B E,k L A M,k D L K,k I K M,k F L B,k D J Q,k L F S,k K A M]),
  ([N E J L,P F J L,P L R S,P K M O,N D E G,N A B I,P B D E,N J L M],[k A A A,k A A F,k A A J,k A A M,k A A O,k M E M,k E I F,k A A L,k F D D,k F E Q,k G B R,k G J T,k G Q Q,k I J I,k D M J,k A B M,k G B E,k K O E,k L A O,k G B G,k D L K]), ([N E I O,P E J L,P O S T,P J L O,P D E F,N A B I,N D E J,P B J L,P K M O],[k A A A,k A A J,k A A M,k A A O,k I S J,k A A L,k F D D,k A B J,k G J T,k K K K,k D L A,k D M L,k I T L,k G O J,k K G O,k G B E,k L G B,k D L J,k F L G]),
  ([N D E G,P I S T,P O S T,P D E F,P J L O,P K M O,N D I O,P L R S,N J L M,N A B D,P D G K,P L R T],[k A A A,k A A J,k A A M,k A A O,k D I Q,k D I I,k A A L,k F D D,k F Q J,k G B R,k J R A,k I J T,k D K A,k E O L,k M K E,k F L Q,k A B Q,k M K F,k D L T,k F S A,k M K G,k F R S,k K R Q,k K S O,k A L G,k F R K,k K E M,k B R A]), ([N A B D,P L M Q,N G M Q,P E G K,P K M O,P D E F,P J L O,N D I O,P D G K,P M Q T,P A G K,N D F G],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k D J T,k M J L,k D D I,k F E O,k F G F,k L M F,k B I G,k A A L,k F D D,k E T B,k L M I,k G L L,k D I D,k D E D,k D E K,k L L B,k G B R,k G J T,k J R A,k G L B,k M J R,k F T J,k D K A,k E K I,k J O J,k M K B,k G K T,k J Q O,k L M G,k F E B,k D E L,k M K I,k I K A,k J D M,k D J D,k F S K,k F S L,k K B E,k L A M,k L F I,k J D S,k D O I,k J I G,k G Q R,k D Q T,k F L Q,k G T M,k J B A])
]
private def rsT14 : List (List Lit × List Cid) := [
  ([P D E G,N D F J,P E G K,N F I J,N D I L],[k A A B,k A A J,k A A K,k A A M,k J D S,k J G F,k B I G,k A A L,k F E A,k J D M,k L A M,k G E S]), ([N E J L,P L R S,N J L M,P A B D,P B D F,N F I J,P O R T,N D E G,N A I J],[k A A F,k A A J,k A A K,k A A M,k M E M,k B K S,k E I F,k G T B,k A A L,k F E Q,k B K R,k G T A,k E J R,k D S L,k D T A,k K O E,k K Q O,k L F S,k F I L,k J K R,k F Q A,k L G Q,k G S B,k F J A,k E B A,k K D S]),
  ([N B D E,N D E J,P K M O],[k A A A,k A A J,k A A M,k A A O,k D S Q,k A A L,k F D D,k G I T,k K K K,k D S M,k G E A]), ([P L M Q,P K M O,P D E F,P J L O,N D I O,P E G K,N G M Q,P D G K,P M Q T,P A G K,N D F G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k M E M,k M J L,k M K J,k D D I,k L M F,k A A L,k F D D,k L M I,k G L L,k F Q J,k G J T,k L K G,k G T B,k B D B,k M K K,k M K L,k J O Q,k M K M,k F G I,k F G K,k K G O,k K R Q,k F Q A,k G Q D,k G S B,k J K G,k E B A]),
  ([P B D E,P J L M,P D G K,P G K L,P D E F,N F I J,P E G K,N B I J],[k A A E,k A A G,k A A J,k A A M,k I J T,k F F D,k A A L,k K E T,k L A Q,k G B E,k L G B,k I J I,k F R I,k J E Q,k K J A]), ([N G K M,P D E F,N D I O,P J L O],[k A A A,k A A E,k A A G,k A A J,k A A M,k A A O,k M J L,k F E D,k F F D,k A A L,k D B M,k D R T,k E F D,k E L E,k E R D,k E T S,k F D D,k F E E,k D B L,k B A L,k B M M,k F Q J,k G B R,k G J T,k L K G,k J Q L,k I K B,k B D B,k M K O,k F D G,k F D R,k J R B,k J G F,k M K Q,k I M A,k D I Q,k G S B,k G T B,k F Q A,k J F F,k L A Q]),
  ([N D E G,N F I O,N D I O,P D E F,P J L O,N B D E],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k A K T,k A L E,k M J L,k M K R,k A F M,k D I Q,k D S J,k D S L,k D D I,k F F D,k A A L,k F F T,k F B O,k F E Q,k F G D,k E J D,k A F F,k D B D,k A A T,k D D R,k D E J,k L A F,k K E Q,k A B F,k D D Q,k D E I,k B O E,k B D B,k B Q K,k J G D,k K E S,k B E T,k A J O,k F O G,k A J M,k L E T,k A G J,k E A L,k F J M,k K D D,k B F G,k L E F,k F I R,k J I K,k L F I,k F D G,k F Q L,k L A Q,k G T B,k J F F]), ([P D G K,P J L M,N E J L,N E G K,N B D E,P B D F,N D I O,N F J L,P G K M],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k D S J,k J Q Q,k D D I,k D B D,k F F D,k A A L,k F F T,k E T B,k F G D,k B B E,k J F F,k F Q L,k G B T,k G L I,k G L K,k J Q R,k G T B,k D G F,k E R I,k D J D,k F G B,k B I J,k J O L,k G L M,k L I T,k K B I,k D Q R,k G R A,k I A I,k F L Q,k J B D]),
  ([N G K Q,P D L M,N A B D,P D G J,N B I J,N D G K],[k A A E,k A A G,k A A J,k A A M,k A A O,k B B G,k D O M,k F F D,k A A L,k D F S,k B B F,k G Q S,k B E I,k F L Q,k D K I,k J B D]), ([N B I O,N F L Q,N A B D,N F K Q,P D L M,P B D F,P F K O],[k A A E,k A A G,k J A J,k F F D,k A T R,k J B D,k B A A,k D K I]),
  ([N L M R,N G I O,N L M Q,P D G J,N B I J,N A B D,P B D F,N E F K,N G J R,P D E K,N F I O,N D I O,N D G K,P D E Q],[k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k D J L,k E S M,k F F D,k A A L,k D G D,k E T B,k F G D,k F G E,k E Q A,k K B I,k M L A,k L I R,k F T F,k L A K,k J E S,k I K B,k E O A,k L B L,k L B M,k D Q K,k M L B,k F L Q,k G O M,k G Q S,k L A A,k I B O,k E Q D]), ([N A B D,P J L M,N D I O,P D E G,P B D F,P G K M,N F I O,N E F K,N D G K,N B D E],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k D J L,k D I T,k D J D,k D D I,k F F D,k B A K,k A A L,k D G D,k E O T,k F F T,k E T B,k G B T,k J R B,k L A Q,k E L T,k G L K,k K A K,k G L D,k E S M,k J F E,k J O R,k I J M,k D G A,k G B I,k F F Q,k L I D,k D F K,k J F K,k D F J,k F T E,k M L D,k G L M,k F G B,k L B K,k L I S,k I K B,k J O L,k J E S,k E R I,k L A K]),
  ([P B I O,P A B D,N D I O],[k A A J,k A A M,k A I Q,k A A L,k A I R,k F L Q,k A B D]), ([P B D L,P M Q T,N F I O,P J M O,P B D F,P A B D,P E K Q,P F L M,P D E J,N A I J,N B D E,N B G L,N D J L],[k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k M E M,k A G B,k A I J,k A J F,k F F D,k A A L,k F G D,k G T D,k G S I,k K R A,k A M T,k F Q F,k J K R,k K M M,k L A A,k F I L,k F I G,k E J D,k L A G,k L F Q,k E K S,k L M D]),
  ([P J L M,N F I O,P J M O,N D I O,P D E G,P B D F,N B D E,P G K M,N E J L,P D E F],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k D E T,k D S R,k D D I,k D B D,k F F D,k A A L,k F F T,k F E Q,k F G D,k J Q S,k F Q L,k J R B,k L A Q,k D E J,k G L K,k B B M,k J G O,k D E I,k E S M,k F B B,k F F I,k M K T,k J G D,k M L E,k G T B,k M L F,k A T D,k J F D,k J F E,k E K F,k E R I,k D S T,k J D B,k M L G,k E B I,k J L B,k J L D,k A G K,k F I L,k G Q I,k F J M,k L F T,k F Q F,k K D E,k L A A,k B I T,k F I G,k L I M,k E J D,k J O K,k L A G,k K M M,k E Q R,k L F Q,k L M D]), ([N A I J,N F I S,N G J O,P J L O,N D G K,N J L M,P A B D,P D G J,P B D F],[k A A F,k A A J,k M E M,k G T D,k G T B,k F G D,k E A L,k E J R,k L I M,k B R S,k L F T])
]
private def rsT15 : List (List Lit × List Cid) := [
  ([N D F G,N D F L,P L M Q,P J L O,N J L M,P A B D,P B D F,P G K M,P D E G,N F I J,N D I O,N F I O],[k A A A,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k E J D,k A A L,k F D D,k F F T,k F F B,k F G D,k L A F,k D E J,k E K R,k E Q O,k D E I,k A M S,k F G M,k J D M,k J O K,k A G K,k F I K,k F I L,k F J M,k L F I,k K D F,k J I K,k M L J,k F Q J,k F Q K,k E S Q,k B K O,k J I J,k D S T]), ([N A G I,P A B D,P J L O,N F I O,N J L M,P B D F],[k A A D,k G Q I,k G S I,k J K T,k E B A]),
  ([N D F J,P A B D,N J L M,P J L O,P B D F,P G K M,P D E G,N F I J,N D I O,N F I O,P D E J],[k A A J,k A A M,k E J R,k M L L,k J O Q,k A A L,k B R S,k E S B,k F Q F,k B R R,k K T Q,k F I R,k F I G,k M L K]), ([P A B D,N J L M,P D E F,P J L O,P D E G,N F I J,N D I O,N F I O,P D E J],[k A A A,k A A F,k A A M,k M E M,k M J K,k M K R,k F G D,k M L M,k F I O,k G T B,k K T M,k F Q K,k E T G,k M E O,k F I I,k E J F]),
  ([N F J L,P K Q T,P D E Q,P D E F,P L M Q,N D I O,P J L O,N J L M,N G K Q],[k A A A,k A A B,k A A D,k A A F,k A A J,k A A M,k A A O,k M E M,k M J L,k M K R,k E E O,k E J R,k E O L,k D D I,k F E G,k A A L,k D B L,k E T B,k K T M,k A G L,k A L L,k J D O,k J Q S,k B O K,k E E I,k E O D,k J O Q,k B O J,k A G E,k J D Q,k K G F,k E T G,k E T J,k F A G,k G B S,k L L F,k F T A,k L M I,k F S T,k J E A,k L J G,k D Q K,k K A K,k G Q T,k J A S,k F L Q]), ([P D J L,P G O S,P F J L,P J L O,P E F G,P A E F,P L M Q,P M Q T,P B D J],[k A A D,k A A J,k A A M,k F T O,k I T R,k J A S,k A A L,k L M G,k F L Q,k F L L,k G O M,k D L O,k K T Q,k G B I]),
  ([N F G J,P F J L,P D E Q,P J L O,P A E F,P L M Q,N F I O,N A B D,N G M Q,N G J Q,P K Q T,P D E F,N D I O],[k A A A,k A A F,k A A K,k A A M,k M E M,k B R S,k B O B,k E O B,k L A T,k J Q F,k B M M,k E T G,k E T B,k B R R,k B O A,k J O E,k B M L,k L L F,k L M B,k J T B,k K B L,k B S O,k J R G,k J R I,k L F L,k B O Q,k D K A,k D K G,k F A G,k I S L,k L M I,k M L R,k K A K,k G B G,k L F S,k D L K,k F L B]), ([N G K Q,N J L M,P J L O,P D E K,P L M Q,N A B D,N F I O,P D E F,P D E Q,N D I O,P A E J,N E G K],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A M,k A A O,k M J L,k M K R,k D Q R,k E R F,k D D I,k D A D,k A A L,k D B L,k F F T,k A F G,k M L Q,k D D R,k F S M,k G A F,k D D Q,k A E E,k B Q K,k M L S,k A R R,k L A F,k E J F,k E Q O,k K T K,k L A J,k G Q K,k G D A,k E S Q,k A K O,k J J L,k G R A,k J A S,k F L Q]),
  ([P F J L,P D J L,N F I O,N J L M,N D I O,P D E G,P G K Q,P J L O,N A B D,N F J K],[k A A D,k A A F,k A A J,k A A M,k M E M,k B E D,k J Q F,k A A L,k F G D,k A T A,k D O E,k A S T,k D K A,k F T R,k I T R,k J A S,k L I M,k F L Q,k J O K,k E Q O,k L A F,k E J D,k G O L,k K T Q,k B T R,k G B I,k B T Q,k D L O,k F L K]), ([P D J L,N J L M,P J L O,P D E F,N D I O,P D E G,P G K Q,N F I O,N A B D],[k A A A,k A A F,k A A J,k A A M,k M E M,k B E D,k M J L,k M E O,k J K T,k A A L,k F G D,k D E J,k G B S,k D E I,k F S L,k L F D,k M M A,k E E O,k E O L,k A G L,k J O G,k F T R,k J A S,k L D K,k L I M,k F L Q,k J O K,k G Q T,k E Q O,k D Q K,k J Q L,k J E A]),
  ([N A E F,N F L M,P D E F,N E F M,N D I O],[k A A F,k A A K,k A A O,k D Q L,k D Q M,k F F T,k J O J,k L E O]), ([P G J L,N G I O,P K M O,P D F J,P D E F,P J L R,P L R S,N D I O,P J L O],[k A A M,k A A O,k G F L,k L J G,k M I I,k A R O,k J E A,k F S G,k E O T,k K T T]),
  ([N F J L,P O R T,P L R S,P D E F,N J L M,P K M O,P J L R,N D I O,P J L O,P D E Q,P B D G,P G L O,N B I J,N E F M,N F I J],[k A A D,k A A F,k A A J,k A A M,k M E M,k B R O,k D R Q,k E E O,k E J R,k E O L,k F A Q,k M J L,k M K R,k E F G,k A A L,k E T B,k F G D,k B R L,k A E O,k A K E,k A L L,k I J T,k J D O,k K T M,k L I A,k F Q M,k G G E,k M M D,k F Q A,k G E F,k F S S,k G T B,k A E B,k G Q T,k K G I,k M M E,k D I T,k F L Q,k E K R,k M E R,k M L T,k J A O,k J A M,k J B O,k K A B,k L I M,k D L F,k L F R,k L L I,k F L B]), ([N F I O,N F I J,N D I O,P D E F,P J L O,N B D E],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k M J L,k M K R,k M K S,k D D I,k F F D,k A A L,k F D D,k E T B,k F G D,k D B D,k D D R,k D F B,k D D Q,k B D B,k B Q K,k J G F,k B I F,k D S Q,k J O Q,k M L I,k D R D,k E S B,k M L O,k D I T,k D J D,k K B L,k M L T,k L I T,k M E O,k M M B,k G B S,k B D T,k J J J,k J J L,k J J Q,k K A K,k B D R,k E S Q,k E S R,k D J L,k D K G,k L A O,k L M F,k L M I,k I S L,k D E K,k M M F,k G B G,k L F O,k L F S,k D L K,k A B M,k F L B,k F L Q,k D E L,k L L E,k L L I,k L L J,k L M G,k B L S,k L I M,k E O J,k B J B,k J A M,k B F S,k E K R,k B F I,k G J O,k L J F,k B J I,k E E G,k L K A,k F K S,k K T Q]),
  ([N J L M,P F J L,P J L O,P F G S,P A B F,N A F I,P G J L,N D J L,N B D E,N F I J,N E J L],[k A A F,k A A K,k A A M,k A A O,k M E M,k E B A,k E M B,k A A L,k E T B,k G S B,k D I T,k D J D,k J J L,k K A K,k E S R,k L M F,k L M I,k G J Q,k D R I,k E E G,k A E M,k F K T,k K T Q,k L K A]), ([P F J L,P G J L,N B F O,P J L O,P F G S,P A B F,N A F I,N D J L,N B D E,N F I J,N E J L],[k A A E,k A A G,k A A M,k M M I,k F F D,k G J M,k L A E,k E E G,k A K D])
]
private def rsT16 : List (List Lit × List Cid) := [
  ([P G J L,N D J L,P B D F,P F G S,N D F J,N E F J,N B F O,P J L O,P A B F,N A F I,N B D E,N F I J,N D I O],[k A A E,k A A F,k A A M,k A A O,k I T M,k A A S,k A F K,k A E O,k J Q L,k A A L,k F F T,k M M G,k E A I,k A S K,k F M L,k A F L,k I K R,k B I F,k D S Q,k J M E,k M M J,k B M R,k B O S,k D R Q,k B M S,k G K R,k E J D,k E S M,k F I J,k J F A,k D I T]), ([N F J L,P F I O,P B D F,N D I O,P J M O,N B D E,N F I J,N E F J,P G K L],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k A S K,k B O S,k E O L,k K E T,k D D I,k K F A,k F F D,k A A L,k F F T,k F G D,k A S M,k D S J,k D D O,k D S Q,k F Q A,k L F M,k G L K,k J D M,k G S E,k E S M,k F F I,k J F A,k D I T,k D M O,k F I J,k I D F,k K M M,k E J B,k E B I,k G J L,k J L I,k G Q E,k E A I,k J M I,k E Q R,k L L D,k L L G,k L M D,k B Q T,k K D Q,k B R A,k F J A]),
  ([N E G J,P E K Q,P B D F,P D G J,P F J M,P M Q T,P A B D,N G J M],[k A A F,k M E M,k E Q R,k F G D,k L G S,k L M D,k K M M,k F J A,k K D Q]), ([N D E G,N B G K,P J L M,N A F I,N F I J,N G J L,P G K M,N E I O,N B D E],[k A A E,k A A F,k A A G,k A A O,k M E M,k D R M,k D S J,k D S K,k F F D,k F F T,k F G D,k K K E,k G L I,k K K F,k G L K,k D G F,k E F F,k F G B,k A K K,k G L M,k G S D,k L I R,k D L R]),
  ([P A B D,P F J M,N B D E,P B D F,N D I O,N G J L,N D F I,N F I J,P J L M,N A F I,P G K M,N E I O,P J M O,N G I O],[k A A E,k A A F,k A A G,k A A M,k A A O,k M L F,k A S J,k E J L,k G S B,k D B D,k F F D,k F F T,k J D I,k J M M,k K K L,k G L K,k A J B,k I M A,k D S R,k E S M,k F F I,k E B I,k M M O,k G S E,k I L R,k J L I,k J D M,k G Q E,k B I J,k E A I,k E R I,k G S F,k J M I,k J M J,k M M M,k B L O,k D L D,k D M R,k I B M,k J M F,k E E D]), ([P J L M,N F I J,N D I O,N B D E,P D E F,P J L O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M J L,k M K R,k M M G,k D D I,k F F D,k A A L,k F F T,k D B D,k A S K,k B Q B,k D F B,k G J B,k J R B,k B Q S,k F Q A,k F S K,k G B E,k L F M,k G L K,k A T J,k J M A,k D S M,k B Q R,k D L J,k E S M,k M M L,k G E A,k F L F,k B R M,k L A E,k K K L,k M M K,k A K D,k E E F,k G J L,k M M Q,k D I Q,k D I T,k J D M,k J F K,k B I J,k I J J,k E R I,k D J M,k J M J]),
  ([P G J L,N A F I,P J L O,P B D F,P F G S,N B F O,N D F J,N E F J,P A B F,N B D E,N F I J,N D I O],[k A A D,k A A J,k A A M,k J Q L,k M M K,k A A L,k B A L,k E A I,k I T J,k B A K,k D K A,k F I J,k G Q E,k E J B,k J L F,k G J L]), ([N F I J,N B D E,P J L O,N D I O,P D E F],[k A A E,k A A J,k A A M,k M J L,k M K R,k M M G,k M M R,k A A L,k D B D,k A S K,k B Q B,k B Q E,k J O F,k B Q S,k F Q A,k F S K,k G B E,k L F M,k A T J,k J M A,k D D Q,k B Q R,k D L J,k B F J,k F L F,k D S M,k M M S,k J M D,k E Q O,k F D G,k J D M,k M J F,k D S J]),
  ([N B D E,P D E F,P J L O,N D I O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A K,k A A M,k A A O,k M E M,k M J L,k M K R,k M M T,k D D I,k F F D,k A A L,k F D D,k F F T,k F G D,k D B D,k F S J,k G D G,k G J S,k K T G,k D D R,k L A R,k G K B,k D E D,k G J T,k G K A,k A S J,k F F Q,k D D Q,k J O J,k E S Q,k E K O,k M E O,k B D B,k K F E,k J M G,k D S M,k F D G,k G D T,k G K E,k M J F,k J J D,k B J A,k D S T,k B I T]), ([P F I J,P D E F,N D I O,P J L O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A K,k A A M,k M E M,k M K R,k M O A,k G D G,k D D I,k G B B,k G E Q,k G J R,k G J S,k F F D,k A A L,k F G D,k D B D,k L A L,k A S J,k F F L,k F F Q,k G K B,k D E D,k G K A,k L G Q,k E K O,k E Q L,k M E O,k F R K,k J M G,k B I A,k K R O,k F D G,k I I O,k M J F,k E G Q]),
  ([P E G K,N G K Q,N D I L,P G K M,N F I J,P D G J,P L M Q,P J L O,P D E F,N E F L,N J L M],[k A A E,k A A F,k A A J,k A A M,k A A O,k K F O,k D B D,k A A L,k F F T,k D E J,k F Q D,k L F I,k D E I,k G D I,k K E S,k A E Q,k G K E,k G S F,k J J G,k D O M]), ([N G K Q,P L M Q,N D I O,P E G J,P D G J,P J L O,P D E F,N J L M,N E F G],[k A A A,k A A B,k A A D,k A A F,k A A K,k A A O,k J Q L,k M J L,k M K R,k M O A,k M O B,k E O D,k D D I,k F F T,k B T K,k K T M,k F D B,k B R S,k F S M,k B D B,k B R R,k F R G,k M O D,k D Q R,k E G Q,k G R F,k I K A,k J D M,k A K O,k F M K,k G D A,k K T K]),
  ([P E F I,N D G K,P D G J,P F J O,P G K Q,P D E F,P A D E,P B D E],[k A A F,k A A J,k A A M,k M E M,k F M A,k G O J,k F G I,k A A L,k F G D,k L F T,k D J L,k F L Q,k L I M,k J A M]), ([N E G K,N G L M,P D E F,P B D E,N F I J,P D G J,P F J O,P G K Q,N D E G],[k A A F,k A A J,k A A K,k A A M,k M E M,k A O G,k D M G,k E G R,k A A L,k F G D,k A O E,k L I T,k M O F,k K G M,k F Q A,k G B E,k G S F,k I J J,k D O O,k D J L,k F G K,k G Q D,k K R Q,k J K E]),
  ([N J L M,N G J L,P J L O,N D I O,P D E F],[k A A A,k A A F,k A A K,k A A O,k M E M,k D A J,k E K R,k E Q O,k E T J,k F D G,k M K R,k M O A,k M O B,k D I M,k F G D,k D A G,k F R B,k D I L,k E O E,k M O E,k F G A,k L I T,k M E O,k B O O,k G B S,k B O M,k I J T,k I K A,k F R G,k E O L,k B R Q,k M O G,k K F O,k K R D,k L G E,k F R J]), ([P E G K,P G K Q,P D E F,P J L M,P B D E,P G K L],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k M E M,k D D I,k F F D,k A A L,k F G D,k G B T,k K R D,k I J T,k F R J,k K E T,k L G D,k L A Q])
]
private def rsT17 : List (List Lit × List Cid) := [
  ([P F J L,P D G J,N D I O,P D E F,P G K Q,P J L M,P J L O],[k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k B R S,k M K R,k M O A,k M O B,k F F D,k A A L,k F F T,k D B D,k J R B,k L A Q,k G K K,k M O J,k B D L,k B Q S,k F Q A,k G B E,k B Q R,k D L J,k I J I,k I J J,k F L F,k A M S,k A Q E,k M O G,k A O E,k I T O,k D J L,k A I J,k F G K,k G Q D,k E B I,k K R Q,k J K L]), ([P F I O,N D G L,P D E F,N L M Q,P B D E,N F I J,P D G J],[k A A E,k A A G,k A A J,k A A M,k E M M,k F F D,k A A L,k B B D,k F Q A,k G B E,k G S F,k I J J,k A D R,k D J L,k D Q D,k F G K,k G Q D,k K R Q,k J K L]),
  ([P A B D,N F I O,N L M Q,P B D E,N D G L,P D E F,P D G J,N A I J],[k A A E,k A A G,k F G I,k B A M,k G T A,k F F D,k A Q J,k K G T,k E I R]), ([N D E G,N F I O,P G K Q,P D E F,P B D E,P D G J,N E F J,N L M Q,N D G L,N E G K],[k A A E,k A A G,k A O J,k A O G,k D M G,k F F D,k E I R,k A O E,k K G T,k K I B,k M O F]),
  ([P G L M,P F L M,N L M Q,N A I J,N B I J,P D G J,N G J M,P B D E,P G K Q,P D E F,N E G K,N D F G,N F I J,N D I O],[k A A E,k A A F,k A A G,k A A J,k A A M,k M E M,k I J T,k E J E,k E M M,k E S M,k F F I,k F F D,k A A L,k F G D,k J Q R,k B B D,k M O L,k L A K,k M O M,k M O O,k J E S,k D J L,k A M S,k I K A,k E Q R,k L M D,k F T E,k K M M,k A R G,k D M O,k A R F,k G Q Q,k D K F,k F L Q,k I M S,k J A M,k J B S,k G T G,k K I L,k I A R,k E I R]), ([P D G J,P G K Q,P D E F,N D I O,P J L M,P J L O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k M J L,k M K R,k M O A,k M O B,k M O K,k D D I,k B A D,k F F D,k A A L,k F F T,k F G D,k D B D,k D F B,k F Q L,k G B T,k G F I,k G L K,k L I T,k M O J,k J Q M,k I J T,k B G F,k E Q D,k L A A,k F R A,k E O A,k I K B,k M O Q,k E R I,k F R O,k K I A,k M O G]),
  ([N D E G,N E G L,N D G J,P D E F,P B D E,N F I O,N E F J,P J M O,N L M Q,N D G L,N E G K],[k A A E,k A A F,k A A G,k A A J,k A A M,k M E M,k A O M,k D M I,k A K T,k E M M,k F F I,k F F D,k F G F,k E G M,k A A L,k F G D,k E I R,k E J D,k K G T,k K I B,k L A G,k F G I,k F L T,k F M A,k G O J,k E K S,k L F G,k F L Q,k L M D,k E K T,k L F Q,k J B G,k K A A,k I M I,k D K F]), ([P E L M,P F G J,P D E G,N F G L,P D K L,N D E K,N A B D,N E G J,N D G J,P J R S,P D E F,P B D E,N F I O],[k A A E,k A A F,k A A G,k A A J,k A A M,k M E M,k F F D,k A A L,k F G D,k K G T,k K I L,k F R E,k L F Q,k K A A,k K M M,k D K F,k D M O,k I M S,k G O J,k J B M,k F L Q]),
  ([N B G I,N F I O,N L M Q,P B D E,N G I L,P D E F],[k A A E,k A A G,k I O G,k I I Q,k F F D,k E I R,k K G T]), ([P D E L,N E G J,N B I J,N D E K,P F L M,P F G J,P J R S,N A I J,P B D E,N F G L,N D J L],[k A A E,k A A F,k A A G,k A A J,k A A M,k M E M,k I M R,k A Q J,k F F D,k A A L,k F G D,k G B A,k G T G,k K M M,k D M O,k G Q Q,k I A R,k F L Q,k J B S]),
  ([N F I O,N D E K,P B D E,N D G J,P D E F,N L M Q,N B I J,N A I J,N D J L,P J M O,N G I L,N D G L,N E G K,N E F L],[k A A E,k A A G,k A A J,k A A M,k M E M,k I J T,k M Q A,k E L G,k E Q D,k E M M,k F F I,k F F D,k A A L,k L A K,k G B I,k B F E,k L A A,k M O S,k F R A,k I K A,k E O A,k L A G,k E K S,k L M D,k M Q B,k E I R,k K G T,k M O T,k F G I]), ([P G K Q,N G J L,P D E F,N D I O,P J L O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k M J L,k M K R,k M O A,k M O B,k M O I,k D D I,k B T K,k F F D,k A A L,k F F T,k F G D,k A F G,k D B D,k M O R,k D D O,k D F B,k F Q L,k G B T,k J R B,k G L K,k M O J,k B A S,k J F J,k E M M,k E S M,k F F I,k B I F,k E L G,k J F K,k M Q D,k F Q A,k G B E,k L F M,k L G B,k I J I,k F R D,k F R I,k A Q J,k D M L,k E M T,k K I R,k E I R,k G J L,k K I J,k G Q F,k E G M,k G S G,k I J K,k K I O,k D K Q,k I M I,k E K S,k L L D,k L L G,k L M D,k B Q T,k B R A,k F K F,k K R M,k K R Q,k K A A,k D K F,k G Q D,k I D A,k J K L,k E B I]),
  ([P A B D,N G J L,P B D E,N G K Q,P G K L,N D J L,P J L M,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k D B E,k F G G,k F G J,k D D I,k F F D,k A A L,k F F T,k E M T,k F Q L,k K J A,k G L K,k G J L,k G T A,k A Q J,k J E Q,k E I R,k E A L,k K I J,k G T D,k F G L,k B A O,k E G S,k E L G,k K I R]), ([N D G J,P E L M,P D E F,P B D E,P F L M,N A B D,N G K Q,N L M Q,N G J L],[k A A D,k A A E,k A A G,k A A J,k A A M,k B A S,k B T K,k D F T,k E M M,k F F D,k B A L,k A A L,k E L G,k D B F,k B B G,k B B F,k D K F,k I O J,k G B I,k K I J,k L A A,k F R A,k E O F,k L A K,k G B E,k L G B,k I I O,k F R I,k E G S,k K I R]),
  ([P E G K,P D G J,N F I J,N G K Q,P J L M,P B D E,P G K L,P D E F],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k D D I,k F F D,k A A L,k G B T,k I J T,k M K Q,k K E T,k D O M,k L A Q,k G S F,k F Q A]), ([N D E L,N G K Q,P B D E,N F I J,P J L M,P G K L,P D E F,N D I J,N A B D,N G J L],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k D B E,k A M D,k D D I,k F F D,k A A L,k F F T,k G L K,k E I R,k E K F,k M Q G,k B A B,k M Q I,k G F I,k E G Q,k L A A,k A O I,k F R A,k E L G,k M O L,k E O F,k L A K])
]
private def rsT18 : List (List Lit × List Cid) := [
  ([N G J L,P D E F,N D I O,P J L O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M K R,k M O A,k M O B,k M O I,k M Q E,k D D I,k B T K,k F F D,k A A L,k D F S,k F F T,k D B D,k J Q S,k G B T,k J R B,k D B F,k G L K,k I J T,k M Q F,k M Q J,k A Q J,k A Q K,k I O G,k I J I,k B G B,k G B I,k G B E,k E Q D,k L A Q,k L A A,k K E T,k F R A,k E G Q,k E O F,k I K A,k L A K,k B I J,k E R I]), ([P F J L,N L M Q,P B D E,N F I O,P J L O,P D E F,N F G I],[k A A E,k A A G,k A A J,k A A M,k B M I,k K T Q,k F F D,k A A L,k L A E,k G B I,k E S B,k I I Q,k K G O]),
  ([N L M Q,N F I O,P D E F,N D I O,P J L O],[k A A A,k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k M E M,k M O A,k M Q K,k F F D,k A A L,k F G D,k J Q L,k L A F,k B A L,k E K O,k E O A,k B A K,k G B S,k F G G,k F R A,k I J T,k D K A,k M Q L,k E O L,k F T M,k L I D,k G B I,k I I Q,k I J L,k K G T,k A Q J,k E I R]), ([N F I O,P D E F,P J L O,N D I O],[k A A A,k A A D,k A A F,k A A J,k A A M,k A A O,k M E M,k M O A,k M Q K,k M Q M,k A A L,k F F T,k F G D,k J Q L,k L A F,k G K R,k E K O,k E O A,k G B S,k F R A,k I J T,k E O L,k K T Q,k G B I,k I I Q,k I J L,k K G O,k E I F]),
  ([P D E F,N D I O,P J L O],[k A A D,k A A E,k A A G,k A A J,k A A M,k M O A,k M O B,k M Q K,k M Q O,k F F D,k A A L,k G B E,k L F M,k L G B,k I J I,k F R D,k F R I,k E M T,k E O A,k K I M,k G J L,k G J M,k E G M,k E I F,k I I O,k K I F]), ([P F I O,N D I O,P J L O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k A S K,k M Q Q,k D D I,k F F D,k F G F,k A A L,k F D D,k F F T,k F G D,k A S M,k A M K,k J M K,k D I D,k D E D,k G I A,k A L I,k E F Q,k A O S,k G J R,k G J S,k G J T,k G K A,k G K B,k K T O,k F D T,k F F Q,k F E D,k E I D,k E K O,k M E O,k B I F,k J L M,k F D G,k G I G,k M J F,k J E F,k K F E,k F O O,k D O M,k G R T]),
  ([P E I L,P F J L,P D G J,P J L O,P L M Q,N E F G,N D F J,N D E F,P E F I,N F I L,N D I L,P E L O],[k A A A,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k E F L,k B J Q,k A A L,k F D D,k F F T,k F E Q,k B K G,k F O Q,k G A O,k G J F,k B K F,k A E A,k A J O,k E J M,k J J I,k K T K,k K T L,k D K J,k F E D,k F E E,k D Q I,k D T Q,k F K Q,k G I T,k L M I,k G O T,k I J F,k G I E,k D K A,k D J Q,k I T F,k K A M]), ([N A B D,N J L R,N B E I,N E I L,N B D G,N D J K],[k A A F,k M E M,k D J Q,k D K A,k F E Q,k I M J,k K A M]),
  ([P E F J,N E I L,N F I O,P F J L,P L M Q,N G K Q,P D G J,N E I J,N D F J,P J L O],[k A A B,k A A F,k A A J,k A A M,k A A O,k M E M,k B G E,k G I D,k K J O,k K F I,k A A L,k F F T,k A T A,k D O E,k D T Q,k F O Q,k G A O,k G I G,k A S T,k G R T,k I D B,k I J F,k D O M,k J I K,k F E E,k L M I,k G I E,k M Q T,k G O T,k G R Q,k J K T,k E B A]), ([P A B D,N E I L,P L M Q,P B D E,P G K L,P G K M,N G K Q,P E L O,P D G J,N A I J],[k A A F,k A A O,k F I D,k G T D,k F F T,k E A L,k J E L,k J I D,k F G S,k K R K]),
  ([P D G K,N B I L,P A D E,P B D F,P F L O,P G K M,P L M Q,P B D E,N D E F,P G K L,N E I L],[k A A F,k A A J,k A A M,k A A O,k J E F,k J E L,k A A L,k F F T,k D E J,k G I G,k D E I,k J I K,k F M G,k J A K,k K R K,k F L Q,k J I D,k I B A]), ([P F J L,N D F G,P D G J,N G K Q,P B D E,P L M Q,P J L O,P E J L,N E F G,N D I O],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B R S,k B L B,k J Q F,k M Q Q,k M Q R,k D D I,k F G F,k A A L,k F D D,k F F T,k B R R,k B K T,k D M A,k E F R,k D I D,k D E J,k B Q I,k B Q J,k D E I,k B D B,k M Q S,k B J K,k M R A,k E F S,k K T L,k L A M,k L A O,k F Q O,k G D A,k F D T,k F E D,k A E T,k A K O,k M R B,k D J E,k M R D,k D J L,k D O M,k I J D,k G Q S,k G A E,k F L Q,k L F I,k J B F,k E G E]),
  ([N A B D,N E F G,N D E F,N B E J,N J L M,N F J L,P O R T,P E I S,P L R S,N D J K,N D F G],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k M E M,k E F O,k E E O,k E J R,k D K A,k D J E,k D D I,k F A S,k A A L,k F E Q,k A J R,k D D R,k L D A,k D K J,k F T Q,k G J E,k I J E,k A B J,k F K J,k F K L,k F L Q,k L L I,k L R D]), ([N E F G,N G K Q,P B D E,P E J L,P L M Q,N D I O,P D G J,N J L M,P J L O,N D E G],[k A A A,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k E O D,k M Q Q,k A L D,k A A L,k F D D,k F F T,k F E Q,k E F O,k M R E,k L E F,k B G D,k E J R,k K T M,k L D A,k G I G,k F E D,k F E E,k G I T,k J R A,k L M F,k L M I,k F O R,k G A S,k K S I,k M R F,k F G T,k G S Q,k E A B,k J K B,k F O Q,k K T D,k G R Q,k F I F,k E B A,k K D O]),
  ([P J L R,P L R S,P A B D,N E I J,N J L M,N B D F,P D F L,P F G J,P B D E,P L R T,P E J L],[k A A F,k A A J,k A A K,k A A M,k M E M,k K S I,k K T E,k A A L,k F E Q,k F G T,k F I F,k J D L,k K D O,k D T K,k E B A,k L E F,k G R Q,k J K B,k F O Q]), ([N G K M,N E I L,N D E J,N B D F,N F J L,P A B D,N J L M,P D F L,P B D E,P L M Q,P E F G,P F G J],[k A A A,k A A B,k A A F,k A A G,k A A K,k A A O,k M E M,k E I F,k K F J,k F G F,k E T S,k F E E,k F E Q,k D I D,k K F G,k L M I,k F D T,k G L B,k F E B,k M R I,k L D A,k D T K,k J D L,k J D R,k F G R,k K K J])
]
private def rsT19 : List (List Lit × List Cid) := [
  ([N E I L,N F J L,P B D E,P A B D,N G K Q,P E L O,P D G J,N D E J,N B D F,P L M Q,N J L M,P D F L,P E F G,P F G J],[k A A A,k A A B,k A A E,k A A F,k A A O,k A M S,k M R J,k D D I,k F F T,k E G Q,k D B D,k K G D,k M R B,k F Q O,k A E T]), ([N F J L,N B D F,P B D E,N J L M,P A B D,P F G J,P L M Q,N G K Q,N D I O,P E L O,P D G J,N D E J,P D F L,P E F G],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k E E O,k A A Q,k M R K,k D D I,k B A D,k A A L,k F D D,k F F T,k F E Q,k B J Q,k B O T,k G J F,k F K J,k F O Q,k F A L,k G Q A,k B D B,k E A L,k J J G,k F E D,k F E E,k G I T,k L M F,k L M I,k G R Q,k G R R,k I J G,k K T D,k E B A,k D L I,k F I F,k L D A,k K D O]),
  ([P F J K,P E F J,P L M Q,N F I L],[k A A B,k A A F,k A A M,k A A O,k K F I,k F D D,k F F T,k K T L,k G J F]), ([N B D F,P A B D,P J L O,P B D E,N J L M,N D I O,P F G J,P L M Q,N G K Q,P D G J,N D E J,N F L M],[k A A D,k A A K,k M Q R,k J Q L,k A M S,k A O A,k E I F,k E A B,k B T K,k B L B,k M R G,k F D B,k B K T,k B E O,k B Q K,k M R L,k M R M,k J Q F,k D T Q]),
  ([P F J L,P A B D,P J L O,N J L M,P B D F,N F J K,P E F J,N D I O],[k A A A,k A A F,k A A J,k A A M,k M E M,k F I O,k K J O,k M Q R,k A A L,k F G D,k E J Q,k F O Q,k G J A,k G O T,k G R Q,k J K T,k E B A]), ([P A B D,N G K Q,P J L O,N D I O,N J L M,P F G J,P B D E,P L M Q,P D G J,N D E J,N F L M],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k M Q R,k J Q L,k A M S,k A O A,k E I F,k M R O,k F D D,k B T K,k M R G,k F I I,k F D B,k B E O,k E J F,k B Q K,k M R M,k M R Q,k E J R,k K T M,k G T B,k F E D,k F Q J]),
  ([N G K M,P B D F,N F J L,P E J L,P J L O,N D E J,P E F G,N A B D,P D F J,P F G J,P L M Q],[k A A A,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k F E D,k A A L,k F D D,k F E E,k F E Q,k G B R,k G I T,k L M I,k I K B,k I J E,k G A O,k L R E,k G A S,k J B J,k L D A,k F L Q,k D O B,k G Q R]), ([P B D F,N F J L,P L M Q,P F G J,N G K Q,P E G K,N J L M,P J L O,N D E J,P E F G,N A B D],[k A A A,k A A B,k A A D,k A A F,k A A J,k A A M,k A A O,k E J R,k E I F,k D D I,k B M F,k A A L,k F F T,k B L B,k M R S,k B K T,k K T M,k E J F,k I I M,k I K B,k G A O,k A K O,k B J Q,k G D A,k K G D]),
  ([N E I O,P A F G,P F G J,P J L O,P B D J,N J L M,P D F K,P L M Q,P G K M,P E G K],[k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k F O S,k K K E,k A A L,k F F T,k B T K,k F B E,k F D B,k J J O,k B J S,k A J E,k J A S,k K G D,k A J D,k F L Q,k G D A,k G R B,k A K M]), ([P E I J,P D F K,N D I L,P L M Q,P E J L],[k A A A,k A A F,k A A G,k A A M,k A A O,k B J K,k F D D,k F F T,k G I T,k G J F,k F B E,k J J F]),
  ([P G K M,N E I O,P J L O,P F G J,N J L M,P D F K,P L M Q,P E G K,N A B D,N G K Q,N F J L],[k K T M,k D R J,k G Q L,k M S A]), ([N F J L,P E F G,N D E J,N A B D,P J L O,P F G J,N J L M,P L M Q,P E G K,N G K Q,N D I L],[k A A G,k A A M,k A A O,k D I S,k E I F,k M R T,k A A L,k F D D,k D J E,k D J I,k M S B,k J D L,k F R S,k M S D,k E T S,k F E D,k J D R,k K K K]),
  ([N G K Q,N D E J,P J L O,P D G J,N D I O,P L M Q,P F G J,N J L M,P B D E,P E G L],[k A A A,k A A D,k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k A M S,k A O A,k J Q L,k M Q R,k E I F,k F E G,k A A L,k F F T,k F E Q,k E G Q,k B T K,k M R G,k F D B,k B E O,k B F D,k B D B,k B Q K,k G I G,k M R M,k M R R,k M S E,k J Q F,k K J O,k A T A,k E J Q,k B K G,k F O Q,k G A O,k A S T,k G J A,k B K F,k D K A,k D K T,k G R T,k I J F,k M R A,k F K Q,k D O M,k D J Q,k G J F,k I T F,k J J G,k K A M,k F E E,k G I E,k L M I]), ([P E I O,P B D F,P G K M,N D E F,P G K L,P L M Q,P F L O,N A B D,P D G J,N E I J],[k A A F,k A A J,k A A M,k A A O,k A A L,k F F T,k B K G,k G A O,k B K F,k D K T,k I J F,k F K Q,k D J L,k I T B,k J E F,k J I K,k G I G]),
  ([N A B D,P F L O,P G K M,P D G J,P L M Q,P B D E,N D E F,P G K L,P E F I,P J K Q,N F I L,P J L O,P F J L,N D F J],[k A A A,k A A F,k A A J,k A A M,k A A O,k M E M,k L A D,k D J G,k A A L,k D E R,k F F T,k F G D,k D E J,k G J A,k D E I,k M S G,k B J S,k K J O,k D M B,k E F S,k K T L,k L F D,k G D A,k G A E,k M R D,k I J D,k D J L]), ([N E I O,P A B D,P B D E,P J K Q,N D E F,P G L O,P D G L,P J L O,P F J L],[k A A F,k A A J,k M E M,k J K A,k J K E,k K J O,k F G D,k F G T,k E F S,k K S E,k L F K])
]
private def rsT20 : List (List Lit × List Cid) := [
  ([P F J L,P G K Q,P L M Q,N G L M,N D I O,P B G J,P B D E,P J L O,P D G J,P J L R],[k A A A,k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k M E O,k J Q F,k M Q Q,k M Q R,k L E J,k A A L,k D B M,k F G D,k A R M,k E F R,k B Q I,k D E J,k D B B,k F Q K,k G J A,k L I T,k D E I,k M S I,k G T D,k E A M,k J K S,k M S J,k F O Q,k G O T,k G R S,k D T G,k D L S,k L E T,k I S E,k A S R,k F J M,k A S Q]), ([N D E J,N G J L,N D I O,N J L M,P J L O,P B D E],[k A A A,k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k D A J,k E F B,k E I F,k E K R,k E T J,k F D G,k M O I,k A A L,k F F T,k F G D,k D A G,k B I K,k M S F,k D B M,k L I F,k L I T,k M E O,k M S K,k G B S,k G J A,k B G D,k E J R,k K T M,k G I G,k E F L,k M G Q,k I J E,k I K B,k G A O,k E J G,k K J J]),
  ([P G K M,P F G L,N E I O,N D E F,N D E G,N F J L,N J L M,N E J L],[k A A F,k A A K,k M E M,k K T M,k K G I,k F G D,k E F L,k E G Q,k K J J,k L I T]), ([P J K Q,P B D F,P B D E,P D E I,P D E J,P E F L,N D E F,N J L M,N E J L,P L M Q,N F J L,N G L M,P F G J,P E G J],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k A F Q,k A L M,k D D I,k E S E,k A A L,k F E Q,k F G D,k A F O,k D D R,k D E D,k F R S,k F Q K,k G B S,k G T A,k I K A,k I K B,k E J G,k M S M,k D B M,k E L E,k F E E,k D B L,k L M F,k L M I,k E J J,k G L B,k K G F,k D M A,k E F O,k G Q Q,k L D Q,k L E F,k F L O,k F L Q,k I Q K,k J A I,k J A K,k J B F,k E K D,k L D G,k D K J,k K G G,k L L I,k I K I,k F K L,k D J Q,k K S D,k J T F]),
  ([P B D F,P D E J,N D E F,N J L M,N E J L,P F G J,P B D E,P D E I,P E F L,P L M Q,N F J L,N G L M,P E G J],[k A A A,k A A B,k A A F,k A A G,k A A K,k A A M,k A A O,k M E M,k A L R,k B K S,k M S O,k B K L,k A A L,k F D D,k F E Q,k D A F,k D E Q,k K L F,k D E D,k D A R,k E S I,k B R I,k L M I,k E G D,k G L B,k K G G,k E K D,k F B E,k G B R,k I K B,k E J J,k K G F,k D M A,k E F O,k G Q Q,k L D Q,k F L O,k I Q K]), ([N G K M,P F G J,N G M Q,N J L M,N E J L,N D I L,N B D F,P B D E,P E G J,P D E J,P L M Q],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k F E D,k F G F,k A A L,k E T S,k F D D,k F E E,k F B O,k D I D,k F Q J,k G B R,k L M I,k G T A,k I K A,k G L B,k D J E,k D J K,k A L D,k J G J,k K B F,k K G F,k F D T,k D R L,k G R B,k G T O,k F L Q,k J B A]),
  ([N G J L,P B D E,N J L M,N D I O,P J L O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k D A J,k E Q O,k E T J,k F D G,k D F A,k M O I,k M S L,k D D I,k B T K,k F D D,k D A G,k A L M,k F S A,k J Q S,k F D B,k J Q F,k J Q G,k A O S,k B D B,k B R L,k E G E,k M S Q,k A F E,k M G Q,k D B L,k M S R,k K G I,k E G Q,k I K A,k G B R,k I K J,k F B E,k K G G]), ([N B D F,P M Q T,N J L M,P J L O,P G J L,N D I O,N G L Q,N F K Q],[k A A A,k A A D,k A A F,k A A J,k A A M,k M E M,k D F A,k D A M,k J Q L,k M I I,k M Q R,k E A A,k F B J,k B T J,k A A L,k F B O,k D A L,k B A L,k E A I,k E K O,k A F I,k E F R,k B A K,k B R G,k F Q K,k G J A,k A S S,k E B T,k J Q F,k J Q G,k F A Q,k D D A,k L M I,k M F T,k B I B,k B I G,k G I J,k G I O,k K K A,k B K G,k F O Q,k G A O,k B K F,k M G A,k D K T,k D J K,k D K A,k F K Q,k K A L,k I T F]),
  ([P E J L,P D E G,N A B I,N E J K,P J L O,N G I O,N D I O],[k K I F,k J O Q,k G O K,k D M L]), ([P D F J,P L R S,P J L O,N D I O,P G J L,N J L M,P B D F,P E F K,N G L M,N G J Q],[k A A A,k A A D,k A A F,k A A J,k A A M,k A A O,k M E M,k M Q Q,k D A M,k J Q L,k I J M,k A A L,k F B O,k F G D,k A F K,k D A L,k E K O,k G B I,k G B S,k G J A,k I J E,k G A O,k K K A,k E G M,k K L A,k F R O,k K F S,k E K D,k I K Q,k G B L,k J B T,k F L Q,k M T A,k E I F,k K O D,k G Q Q,k D M F]),
  ([N D F J,P D F G,P J L O,N D I O,P E F J,N F J K,N J L M],[k A A D,k A A J,k A A M,k D O E,k E J R,k A A L,k K J B,k K J O,k A Q A,k F O Q,k A O Q,k G Q B,k E G L,k K T Q,k G I J]), ([P E I O,P G J L,P J L O,N J L M,N D I O],[k A A A,k A A B,k A A F,k A A J,k A A M,k A A O,k M E M,k D A M,k D F A,k A Q A,k J Q L,k M Q Q,k M Q R,k D A A,k A A L,k F G D,k D A Q,k B A L,k E A I,k E K O,k L A F,k B K G,k G A O,k E L E,k G J A,k B M M,k E F K,k E J D,k B K F,k D K T,k B M L,k L M L,k F K Q,k M T D,k I T E,k I J E,k J L K,k J L L,k F A Q,k B R L,k M G K,k B O K,k D B E,k D B J,k B O J,k E L L,k M S T]),
  ([N G K Q,P G J L,N D I O,P J L O,N J L M],[k A A B,k A A M,k A A O,k M E M,k D A M,k J Q L,k M Q Q,k M Q R,k D F A,k M T E,k D A A,k D A D,k D B L,k E K O,k L A F,k D A Q,k D B E,k B O B,k E F K,k E J D,k L A S,k B O J,k K J K,k L M L,k E G D,k F A G,k K J O,k M T D,k M S T,k F A Q,k D D A,k L M I,k M T B]), ([P E J L,N G L M,N F J L,P B D F,P G J L,P L R S,P J L O,P B D E,P D E G,N G I O,N E J K,N D I O],[k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k B M R,k K I F,k M Q Q,k M T A,k A A L,k F G D,k F A E,k F R L,k F L Q,k F R O,k L J G,k J B J,k L D B,k I K K,k E G D,k E K D,k K F S]),
  ([N B I O,P O R T,P A F G,P G J L,P L R S,N F J L,N D E F,N J L M,N E J L,P B D F,P D F J,P J L O],[k A A D,k A A F,k A A M,k A A O,k M E M,k F O S,k J B T,k I J M,k A A L,k F G D,k A R S,k D L Q,k I K Q,k L L B,k E K D,k F L I,k K G G,k E G D,k L B J,k L D B,k F S G,k L J G]), ([N A B I,P L R S,P G J L,N E J L,N D E F,N B I J,P D E J,P B G I],[k A A F,k A A M,k M E M,k G Q Q,k A B O,k F B O,k D M F,k D L Q,k K O D,k G B L])
]
private def rsT21 : List (List Lit × List Cid) := [
  ([P L R S,N E J L,P D E G,P E F L,P A F G,P G J L,N F J L,N D E F,N J L M,P B D E,P B D F,P D F J,P J L O,N B I J],[k A A D,k A A J,k A A K,k A A M,k E I F,k D A M,k I J M,k A A L,k M T J,k G B I,k F L Q,k J A B,k M T I,k E S K,k F B L,k L J I,k K I D,k F R L]), ([N E J L,P D F J,P B D F,N B I J,N D E F,P B D E,P D E G,P E F L,P A F G,P G J L,N F J L,N J L M,P J L O,N D I J],[k A A D,k A A J,k A A K,k A A M,k A A O,k M E M,k E I F,k E S B,k D A M,k M T K,k I J M,k A A L,k F B M,k L M I,k G B I,k B T D,k F B G,k K I D,k K G G,k F R L,k D M D,k L J I,k G O K,k K O L,k F L Q,k J A B]),
  ([P B D E,N J L M,N D I O,P J L O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A J,k A A M,k A A O,k M E M,k D F A,k M Q Q,k M Q R,k M S S,k D D I,k A A L,k F F T,k F G D,k D A M,k J Q L,k L A F,k M T E,k M T F,k J Q S,k D E J,k E K O,k B M M,k D R I,k E F K,k E J D,k K K A,k D E I,k G B S,k B M L,k L M L,k B I G,k D Q Q,k E G M,k K J O,k K J Q,k M T D,k B I F,k F A Q,k B R L,k E G E,k M G K,k I J M,k M T L,k G B I,k K I F,k M T A,k F O K,k F R L,k F L Q,k L J D,k L J I,k J A I,k J B J,k M T G,k I K K,k F F Q,k E K B,k L D I]), ([P K L R,N J L M,N D I O,P J L O],[k A A A,k A A B,k A A E,k A A J,k A A K,k A A O,k M E M,k M Q Q,k M T M,k G I S,k G L B,k L K R,k D G B,k D S E,k D S F,k D S M,k D F R,k G E A,k K J O,k K J S,k F A Q,k F B G,k L M I]),
  ([N E J L,P L M Q,P A B D,N D I O,N G K Q,N B D F,N B D E,N J L M,P E F K],[k A A A,k A A B,k A A J,k A A M,k D R D,k K G G,k B K L,k D D I,k K F L,k A A L,k B J J,k B J M,k A E L,k M I D,k F O Q]), ([P D F J,N J L M,N D I O,P J L O],[k A A G,k D F A,k J Q F,k M Q Q,k M T M,k J Q G,k F A Q,k A F K,k D I O,k D S F,k B R L,k M G Q,k M T F,k M T Q,k E K R,k J O Q,k M I E,k M K M,k E E I,k F E D,k K T M]),
  ([N J L M,N D I O,P J L O],[k A A K,k A A M,k M E M,k M Q Q,k M Q R,k M T M,k M T O,k M T R,k A A L,k E F R,k A F K,k D S E,k F F Q,k E J R,k D E D,k D T Q,k K J O,k G G T,k M T E,k M R M,k F D G]), ([N B D G,P B F G,P J L M,N D I O,P E F Q,N B D E,P G K M,N G K Q],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A O,k M E M,k E A L,k D D I,k D B D,k F F D,k F F T,k F B O,k J Q Q,k B B E,k G L I,k G L K,k J Q R,k D G F,k F A B,k F G B,k I K S,k G L M,k J O T,k K Q G]),
  ([N G K Q,P A B D,P J L M,N D I O,P E F Q,N B D E,N B D F,N F G K],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k B O K,k E E I,k D D I,k F F D,k D A D,k A A L,k E T S,k F F T,k B O J,k F Q L,k J R B,k M T T,k G L K,k E A A,k G T D,k F B B,k J F L,k D A O,k L I D,k E B B,k F Q F,k G S I]), ([P G J L,P E F K,P D E G,P G R S,P A B D,P B F J,P O R T,N D I O,P J L O],[k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k J Q L,k M T S,k F F D,k A A L,k F F T,k F G D,k E A I,k J R B,k L I D,k G K R,k F Q F,k L K A,k F B B,k G S I,k G S J,k F J K,k I L T,k K D T,k D L L,k K R E]),
  ([N B D E,N B D F,P J L O,N D I O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k M J L,k M T S,k D D I,k D E M,k F F D,k A A L,k F F T,k F B O,k F G D,k D I O,k D S D,k D S F,k D S G,k D S I,k D D O,k G L D,k F Q L,k G J B,k G L K,k M L F,k D D M,k D S M,k F B B,k F D R,k J D I,k G D S,k G E A,k K F G,k K J R,k K J T,k K K L,k D T G,k O A A,k D G A,k F F L,k E E S,k D S R,k L I T,k F F Q,k A K F,k J Q B,k F A B,k J Q R,k K K F,k D S K,k K M O,k D D E,k D D D,k O A B,k K F D,k A M T,k G T J,k G T D,k I L I,k E E R,k K J S,k D G E,k F G B,k G L M,k K Q G,k L E B,k J O T,k D L L,k I B G]), ([N F K Q,N B D G,N D I O,N F J L,P J L M,N D E J,N B D F,P G K Q],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k E A A,k B O I,k M E O,k D D I,k F B J,k F F D,k E A I,k A A L,k D F S,k F F T,k D T K,k G J A,k L I T,k A M S,k B S K,k G L K,k J Q B,k E A D,k F B B,k F A B,k J Q K,k J E I,k J Q R,k E E S,k K K F,k I L I,k A K G,k F O Q,k D L L,k G R R]),
  ([N D F G,P E F L,P G K Q,N F I O,N L M Q,N B D F],[k A A A,k A A E,k A A F,k A A G,k A A J,k A A O,k M E M,k M E O,k D T G,k D T I,k F F D,k D B M,k F G D,k L K J,k L B E,k L A K,k L A J,k G M A,k L I R,k D G F,k G I I,k F G B]), ([N F K Q,P A B D,N G J L,N D I O,N F J L,P J L M,N D E J,N B D F,P G K Q],[k A A A,k A A B,k A A E,k A A F,k A A O,k E A A,k M E O,k O A E,k D D I,k F B J,k F F T,k F Q K,k G L K,k G T D,k F B B,k J F L]),
  ([N F G J,P B D I,P A B D,P D G J,P M Q T,N G J M,P F K Q],[k A A A,k A A F,k A A M,k M E M,k E T L,k E T E,k F G D,k L M D,k D D J,k L B L,k L L G,k K E I,k F J O]), ([N F L M,P D G J,P G K Q,P B D E,N D I O,N B D F,P A B D,N E I J,N G J M,P F K Q,P E L M,N F I O,N L M Q,N D E J],[k A A F,k A A K,k M E M,k E A B,k E E S,k E Q D,k F B K,k F G D,k O A F,k L E B,k L E M,k B M B,k I S D,k J K M,k B G R,k O A I,k J D L,k M G L])
]
private def rsT22 : List (List Lit × List Cid) := [
  ([P D F G,P F G J,P G K Q,P B D E,P A B D,N D I O,P E J O,N E I J],[k A A F,k A A J,k M E M,k J Q A,k J D L,k F G D,k F G T,k L I M,k K S J]), ([N D F G,P A B D,N D I O,N L M Q,P G K Q,N F J M,N F I O,N B D F],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A O,k M E M,k M E O,k D T G,k D T I,k D D I,k F F D,k D B M,k F G D,k L K J,k L B E,k L A K,k L A J,k G M A,k B R L,k L I R,k D G F,k G L M,k F G B]),
  ([P F G J,P A B D,N A I J,N L M Q,P G K Q,P B D E,N D I O,P D F G,N E I J,P D F J],[k A A E,k A A F,k A A G,k A A K,k M E M,k G T A,k O A K,k A R Q,k F F D,k F G D,k G T D,k J K Q,k L I T,k E B I,k J K O,k A I K]), ([P D G J,P A B D,P B D E,P O Q T,N D I O,N F G J,P F K Q,P G K Q,N B D F,N E I J,P E L M,N F I O,N L M Q,N D E J,P J M O],[k A A E,k A A F,k A A G,k M E M,k J Q M,k F F I,k F F D,k F G D,k E T L,k O A J,k O A I,k L B L,k L M D,k L A B,k A F Q,k E A S,k K D L,k J K D,k F I F,k K T B]),
  ([P E I O,P A B D,N D J L,P B D E,N L M Q,P B D G,N E I J],[k A A D,k A A E,k A A G,k A A J,k A A M,k F F D,k A A L,k F O Q,k K R S,k G Q A,k G R Q,k F G O,k A J F,k E G L,k E B I,k G I J,k J L I]), ([P D E I,N F G J,P M Q T,P G J R,N E I O,P J M O,P B D E,P A B D,P E L M],[k A A E,k A A G,k A A J,k A A M,k M E M,k F G T,k G Q G,k F F D,k A A L,k F Q F,k K I J,k F G L,k E G M,k K K B,k K S F,k E T L,k L M D]),
  ([P A B D,P G K Q,P J M O,P B D E,N D I O,N B D F,N F I O,N G J L,P J L M],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A K,k A A M,k A A O,k M E M,k D D I,k F F D,k F F T,k F G D,k F Q L,k G J B,k G L J,k J R B,k L A Q,k G L K,k G T A,k D T R,k F F I,k A Q J,k O A G,k J Q G,k D I E,k E I R,k L E M,k O A L,k O A M,k L B L,k O A O,k E A I,k O A Q,k O A R,k J K B,k J K L,k A I A,k E B I]), ([P G K Q,N G J L,N D I O,P B D E,N D E F,N B D F,P J M O,N F I O,P J L M],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O A S,k D D I,k F F D,k A A L,k F F T,k F G D,k D J E,k D J I,k G B T,k G J B,k G L K,k L I T,k M F A,k F B B,k J Q B,k J F L,k K F D,k F A B,k I K A,k J Q R,k J E I,k D J M,k K K F,k I J F,k G A O]),
  ([N A E I,P A F G,N D I O,N F J L,N G L Q,N L M Q,N E I J,P D G J],[k A A E,k A A G,k G S A,k G R T,k F F D,k B M Q,k D O Q,k F A B,k J Q R]), ([N A B D,N G K Q,N F J L,N D I O,P J L M,P B D E,N G J L,N D E F,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k D J E,k D J I,k D J K,k D D I,k B T K,k F F D,k F A S,k A A L,k D F S,k F F T,k F B O,k M F A,k F D B,k G B T,k G J B,k D E M,k D B F,k G L K,k B D B,k G L D,k F B B,k F D R,k J F L,k K F D,k J G J,k I K A,k D R J,k E T S,k E G Q,k E G S,k O B A,k F O Q,k K K E,k K K F,k D G E,k F A B,k F G B,k B M Q,k I A K,k G L M,k G R B,k K B J,k F L Q,k J B D]),
  ([N B D G,N G K Q,P A B D,N G J L,P J L M,N D I O,N D E J],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k E A L,k M L F,k D D I,k F F D,k A A L,k D F S,k F F T,k G J B,k J D I,k J R B,k D B F,k G L K,k E A O,k F D R,k J Q R,k J E Q,k E F F,k K K L,k A K I,k F O Q,k G R Q,k G R S,k I M A,k D L R]), ([N G J L,N B D F,P J L M,N D I O,P B D E,N D E F,P J M O,N F I O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A O,k O A T,k D D I,k F F D,k F F T,k F Q L,k L A Q,k G L K,k O B B,k F B B,k F D R,k G T A,k O B D,k A G I,k F J G,k G T D,k J R K,k J F L,k B O J,k E A A]),
  ([N B D F,N D I O,P J L O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M J L,k M Q R,k M T S,k O A D,k D D I,k F F D,k A A L,k F F T,k D F B,k G J B,k J R B,k G L K,k O B E,k F B B,k G B K,k G F K,k G I L,k L I D,k D L Q,k E A I,k E G M,k B T R,k F Q F,k G B I,k L J J,k B T Q,k I J L,k F R Q,k F L K,k K J F,k I T T,k J E O,k D J I,k G Q G,k G S I,k O A Q,k A J B,k J K L,k E B I]), ([P G J L,P A B D,N E F L,P E F J,N E I O,P B D E,P E L M,P J L Q,P J L M,N F I O,P J L O],[k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k B G A,k A A Q,k F F D,k A A L,k F F T,k F K M,k L I D,k G K R,k A K B,k F Q F,k G Q G,k G S I,k J K L,k A J B,k E B I]),
  ([P B D L,P E F G,P A B D,P F L M,N A I J,P B D F,N G I L,N E F L],[k A A E,k A A G,k A A J,k A A M,k I D I,k I B S,k F F D,k A A L,k G T L,k F Q F,k E J D,k L A A,k F I G]), ([P B D G,P F L Q,N E I O,P J M O,P B D E,P A B D,P E L M,N L M Q,P F L M,N A I J,P B D F,N G I L,N B E F,N F I O],[k A A E,k A A F,k A A G,k M E M,k G T D,k D F T,k F F I,k F F D,k F G D,k B S K,k K J T,k I M B,k E L G,k L A K,k E B M,k O B I,k E B I,k J K L,k J L J,k K J G,k L B L,k O A R])
]
private def rsT23 : List (List Lit × List Cid) := [
  ([P D L M,P F G J,N E I O,N D E F,P G K Q,P E F J,P B D F,N D F J,N F I O],[k A A E,k A A F,k A A G,k A A J,k A A M,k M E M,k F F D,k A A L,k F G D,k J L B,k J L D,k D E J,k G I F,k D E I,k L I M,k F S L,k K J G,k L E T,k E F L]), ([P A B D,N E I O,P B D F,N D E F,N F I O,P J L M,P J L O,N D J L],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k A F K,k E F R,k D D I,k F F D,k A A L,k F F T,k F G D,k A A Q,k D F B,k F Q L,k K K L,k L A Q,k D E J,k G L K,k G T A,k G T B,k E F T,k D E I,k F D R,k A Q J,k E I I,k A T D,k G T E,k J E Q,k E I R,k E K F,k K J T,k E D D,k O B G,k B T K,k O B J,k A G E,k E A L,k E E G,k O B K,k E B I,k I B S,k O B I,k F O G,k E B L,k L E T]),
  ([P D G K,P F L O,P B D F,N L M Q,N E I O,N B I J,P A D E,N D E F,N E J L],[k A A E,k A A G,k A A J,k A A M,k F D R,k F F D,k A A L,k J E F,k J E Q,k K J T,k G Q Q,k E K F,k F L Q,k J A K]), ([N E F G,N E I O,N D E F,N D I O,P J L M,N F I O,N A B D,P B D F],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k D M A,k E F L,k E F M,k E F O,k D D I,k F F D,k A A L,k D G D,k F F T,k F E Q,k F G D,k F Q L,k G B T,k J R B,k K K L,k L A K,k L A Q,k F D E,k G L K,k L E F,k E F T,k G L D,k E L G,k O B M,k B A O,k D J L,k E L E,k L A J,k D G E,k F G B,k G L M,k L D T,k L I R,k F S Q,k K J T,k D O M,k A M E,k I M B,k G Q S,k E I R,k G T E,k F L Q,k I A O,k J B L]),
  ([P F G J,P B E I,P E F G,P M Q T,N A B D,N G J Q,N E F L,P D K L,N F G M,N B I J,P B D F],[k A A A,k A A F,k A A M,k A A O,k M E M,k I K D,k I K B,k F D D,k F G D,k D K M,k I M E,k E J J,k D D J,k D K F,k D A R,k L J O,k J T A,k L L G,k K S A,k F K L]), ([P D G J,P B D G,P M Q T,P F L Q,P E F G,N A B D,N E F L,P D K L,N F G M,N B I J,P B D F,N E I J,N D I O,P J M O],[k A A E,k A A F,k A A O,k M E M,k I J F,k F T B,k D F S,k F F B,k F G D,k B S K,k F T D,k O B Q,k E T L,k L B L,k L M D,k F T E]),
  ([P B E I,P A B E,P I S T,P F L Q,P G J O,P B D F,P D K Q,P G J R,P J R S,P E F J],[k A A D,k A A E,k A A F,k A A J,k A A M,k A A O,k M E M,k A B J,k F K L,k A A L,k D F S,k F G D,k K S B,k K S F,k F L Q,k B S K,k J T D,k D Q Q,k I J M,k J A I,k A B G,k L D K,k F L J,k L J I]), ([N B E F,P I S T,N E I O,P B D I,N L M Q,P F L Q,P G J O,P B D F,P G J R,P J R S,P E F J,N A B D,N E F L],[k A A E,k A A F,k A A G,k A A K,k M E M,k D K M,k E M M,k F F D,k F G D,k I M E,k D K F,k K B Q,k O B S,k A F O,k I S G,k J K L,k D K G]),
  ([P J M Q,P G J O,P E F J,P A D E,P E L M,P G J R,P E F G,N E I O,P B D I,N L M Q,P F L Q,P B D F,N A B D,N E F L],[k A A A,k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k K J G,k D F T,k F F I,k F F D,k A A L,k F D D,k F G D,k E E G,k B S K,k L M D,k D D J,k L L G,k O B T,k A J K,k I J O,k G A L,k G B I,k E G M,k K I J,k F M D,k G O K,k L J I,k F L Q,k L D K,k J B E]), ([N F G J,N D G J,N E I O,P J M O,N D E F,P B D F,P E F J,P E F G,P B D I,N L M Q,N A B D,N E F L],[k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k M E M,k K J Q,k A M I,k D M E,k E G E,k E G F,k E G G,k D F T,k F F D,k A A L,k F G D,k F G E,k E I R,k B S K,k B S Q,k L A B,k L B M,k O D A,k B S B,k E J S,k E K S,k B S A,k I J M,k K K B,k E G I,k G B I,k E G M,k K I E,k F M D,k G O K,k L J I,k F L Q,k L D K,k J A I]),
  ([N E F L,N E I O,N A B D,N L M Q,P E F G,N B I J,P B D F,P J M O,N D E F,P E F J,N E I J,N D I O],[k A A E,k A A F,k A A G,k A A K,k M E M,k B F D,k A M I,k E G G,k K J Q,k D J T,k E M M,k F F I,k F F D,k F G D,k E R J,k A O K,k D B S,k D J M,k K J K,k O B R,k O D B,k A R Q,k I K D,k E J S,k I M E,k L M D,k D K F,k G G Q,k K A A]), ([N D F G,N E I O,P E F G,P D F L,N F G K],[k A A F,k A A K,k M E M,k A S E,k E J F,k F G D,k K J J,k L I T]),
  ([N F K Q,P D F L,N B I J,P D F J,N L M Q,N E G L,N D G L,N A I J,P B E G,P B D E,N G J L,N D E F],[k A A E,k A A G,k A A J,k A A M,k E G D,k F B B,k F F D,k A A L,k K F D,k G T F,k I K A,k A O J,k J E I,k E I R,k D O G,k G Q R,k I A M,k F L Q,k J B L]), ([N E I O,N D I O,P J L O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k M Q Q,k M Q R,k M T S,k O B F,k D D I,k F F D,k A A L,k F F T,k F G D,k A F K,k K K I,k D F B,k F Q L,k G B T,k J R B,k K K L,k L A Q,k D E J,k G L K,k O B L,k B J L,k E F T,k D E I,k F D R,k F F I,k O B O,k K F G,k O D D,k K J T,k B S S,k E K F,k B S R,k A T D,k O D E,k I J M,k A G G,k I K B,k G B I,k B M Q,k L I D,k F A B,k F T F,k K K F,k I M G,k O D F,k B S L,k L B L,k L E B,k L E M,k G L M,k J A K,k J K B,k K I D,k F G B,k F L Q,k F R T,k K R F,k D M D,k G O K,k E G M,k G A K,k G A L,k E T L,k L M D]),
  ([P F G J,N D G J,P E F G,N A B D,P M Q T,N F G L,P D K L,N B E I,N E I J,N F I O,P J M O],[k A A F,k M E M,k I J G,k G G O,k F G D,k I M S,k E K S,k D K F,k L M D,k K A A,k G G Q]), ([N F G J,P E F J,P M Q T,N D F J,P O Q T,P J M O,P E G S,P A B E,P A D E,P F L M,P B D F,N B E I],[k A A D,k A A E,k A A G,k A A J,k A A M,k F F D,k E J D,k A A L,k L A B,k I I M,k L A A,k B T R,k G I J,k B T Q,k D Q O,k E D E,k F O M,k F K I,k K J D,k L K A,k L K D,k E J S,k E J T,k L M A,k G I F])
]
private def rsT24 : List (List Lit × List Cid) := [
  ([N A B D,P E F G,N L M Q,P F G J,N F I O,N B E I,N E I J,P J M O,N D J L,N D G K],[k A A E,k A A G,k D J L,k E M M,k F F I,k F F D,k I J F,k B A O,k O D I,k E L G,k G G R]), ([P A B D,N L M Q,N F I O,N D J L,P B D F,N A E I,N E I J],[k A A E,k A A G,k G O T,k G R Q,k F F D,k A J F,k J L B,k E B I]),
  ([N D I O,P J L O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k M Q Q,k M Q R,k M T S,k O B F,k O D G,k D D I,k F F D,k A A L,k F F T,k E F R,k D F B,k G J B,k G L J,k J R B,k L A Q,k F O Q,k G A O,k G E A,k K R S,k G L K,k E F T,k A E A,k D K T,k I J E,k D M K,k F D R,k F F I,k O D L,k A T D,k J F F,k D I E,k E K F,k D J L,k O D J,k I J F,k O D K,k B A O,k D Q F,k E L G,k L A K]), ([N L M Q,N A B D,P J L O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k M E M,k O D M,k D D I,k D E M,k F F D,k A A L,k F G D,k F T K,k D J R,k G F Q,k G G A,k G G B,k G G D,k J L Q,k E Q L,k F D G,k F F M,k G D M,k K K A,k D I Q,k K S L,k F S F]),
  ([N A B D,P J L O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O D M,k O D O,k A A L,k F D D,k F F T,k F G D,k D E D,k F T K,k D J R,k D J S,k G F R,k G F S,k G G A,k J F O,k J J T,k G G G,k F F Q,k F E D,k E Q L,k M E O,k G E I,k F O F,k B I A,k K G L,k A D E,k G O A,k D M K,k D Q R,k G D T,k K G D]), ([N D F I,N B D F,P L M Q,N E I L,P E G I],[k A A A,k A A F,k A A G,k A A M,k A A O,k M E M,k D T L,k D T M,k I I J,k F D D,k F F T,k F G D,k G J T,k G K E,k G K A,k F E D,k M E O,k K G D,k E D I]),
  ([N E G K,N I L M,P F G J,P J L O,N G K Q,P E G J,N F I L,N J L M],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O D M,k O D Q,k D Q R,k E D I,k B I A,k B M F,k F A L,k A A L,k E R D,k F D D,k A E J,k F J L,k F O D,k K T K,k F O Q,k I J A,k B O K,k E O D,k B J S,k G F S,k B O J,k G O S,k F B E,k D Q K,k K G B]), ([N A B E,P D F J,P L R S,N J L M,P J L O,N D I J,N B E G,N E J K,N E F G],[k A A F,k A A J,k A A M,k M E M,k M T R,k O D Q,k D K S,k D L A,k D K J,k A A L,k F E Q,k B D J,k F J L,k B D I,k I I T,k F J T,k E O L,k I S M,k G F D,k K O E]),
  ([N I L M,N G K Q,N A D E,N E I L,P E G J,P F G J,P L M Q,P J L O,N F I L,N A D F,N B D E],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A M,k A A O,k M E M,k O D M,k O D Q,k E O J,k D D I,k A A L,k D B L,k F D D,k F F T,k F E Q,k F J L,k F O D,k K G E,k K T L,k G L K,k D M L,k D O E,k O D S,k K G D,k F E D,k F E E,k G F S,k L M I,k G R M,k I J A,k D R L,k K F T,k D M A,k O D T,k G O Q,k G R G,k E B O,k E B S,k E D O,k G D J,k G E F,k L D A]), ([P A B E,N B F G,N D I J,N J L M,P J L O,N E I O,N F J K,P D E J,P L R S,N F I O],[k A A F,k A A J,k A A M,k M E M,k M T S,k A A L,k F E Q,k F O D,k G R G,k E D O,k G E F,k K G O,k G O Q,k E B S,k K J O,k E E O,k L D A,k G R I,k D L I]),
  ([N G K Q,N F I O,N E I O,P J L O,N A D F,P L M Q,N B D E,P E G J,N A D E],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O D G,k O D Q,k K K A,k D D I,k F G F,k A A L,k D B L,k F F T,k B T K,k D I D,k F J L,k F O D,k D B T,k G L K,k F D B,k D D A,k E F B,k E T J,k B J S,k B Q K,k O E A,k G G G,k B B Q,k G R J,k G R M,k I J A,k I J B,k D L R,k D R L,k I L M,k D B B,k F D T,k F E D,k F E E,k K K J,k L A M,k M K M,k L M I,k D O E,k O E B,k D L A,k O D T,k I L J,k K G F]), ([P D F I,N A D E,N E I O,P E G J,P J L O,P L M Q,N B D E],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k K K A,k O D G,k O D Q,k D D I,k D G R,k A A L,k F F T,k F G D,k D F B,k D E J,k F J L,k F O D,k G E S,k G L K,k K K B,k D E I,k A D I,k E T J,k D A G,k O E D,k L I T,k M E O,k G G A,k G R L,k G R M,k I J A,k D Q S,k D R K,k K G M,k K J J,k D M A,k G D I,k L E T,k B F B,k E B L,k B E T,k G O Q,k D K Q]),
  ([N A D E,P E G J,P L M Q,P J L O,N E I J],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k O D M,k O D Q,k B G T,k D M K,k D D I,k D G R,k A A L,k F D D,k F F T,k D D R,k D F B,k B D J,k F J L,k F O D,k G E A,k K B O,k K D R,k D D J,k G L K,k B B S,k D D Q,k B D I,k A F Q,k K K B,k G L Q,k B J S,k F J T,k O E E,k D A G,k A J I,k A J J,k A L J,k O D R,k E B A,k B F M,k A G T,k A I B,k F J A,k J K T,k J F T,k L G Q,k G R L,k F E L,k F F R,k L M F,k D Q S,k F E E,k J M B,k K I Q,k D M G]), ([P E G J,N E I J,P L M Q,P J L O],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B G T,k O D M,k O D Q,k O E F,k D D I,k F G F,k A A L,k F F T,k B D J,k D E J,k F O D,k G I J,k K D M,k G L K,k B D I,k D E I,k A B S,k A B T,k F J T,k A E L,k G R Q,k I I G,k M G A,k D S M,k D R D,k E B A,k B K I,k E A I,k A G D,k F I F,k B I I,k J K G,k F I E,k J L M,k G I Q,k K R Q,k K T D,k K B R,k E T J,k F G K,k F F L,k L M F,k J D L,k G J R,k F E E,k E F Q,k D B B,k G I A,k D R O,k L A I,k A D G,k D M T]),
  ([P E I O,P D E G,P A B D,N E I J],[k A A J,k A A M,k A A L,k G E A,k K R S,k D S M,k F G O]), ([P A B E,N K Q T,P J L O,N E I O,N E J K,N J L M,P B E G,N D I J],[k A A D,k A A F,k A A J,k A A M,k M E M,k O D M,k A A L,k F G D,k A Q B,k F O D,k A Q D,k G O R,k G R G,k A B T,k B I D,k A J T,k E D O,k D M L,k E E B,k K I F,k J M Q,k K O A,k G F I,k F M S,k D O K])
]
private def rsT25 : List (List Lit × List Cid) := [
  ([N M Q T,P D F J,P J L O,N J L M,P E F G,N D I J,N E J K,N E I O,P B E G],[k A A D,k A A J,k A A M,k A A O,k O D M,k O D Q,k A A L,k D G J,k F B G,k B D J,k F J L,k D G I,k B D I,k O E J,k F J T,k D L A,k I S M,k K G G,k D K L,k I I L,k I I T,k E O L,k J M T,k K T Q,k A I L,k G F I,k E A G]), ([P G I O,P O R T,P A B D,P D G S],[k A A D,k A A J,k A A M,k A A L,k G F I,k L K A,k E A G,k F J K]),
  ([P B E F,N G I O,P J L O,N J L M,P E F G,N D I J],[k A A M,k O D M,k O D Q,k A A L,k F J L,k I I L,k I I T,k K T Q,k E O L]), ([N A B E,N J L R,P J L O,N B E F,N E J K],[k A A F,k A A J,k A A M,k M E M,k O D M,k O D Q,k D K O,k D L A,k A A L,k F B O,k B D J,k K O D,k B D I,k I S M,k F J T]),
  ([N F I O,P B E G,P J L O,N D I J,N E J K,P G J L,P L M Q,N E I O],[k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k O D M,k O D Q,k L A F,k A A L,k F F T,k A S L,k B M M,k E O A,k B D J,k F O D,k K E B,k G K R,k A S O,k B M L,k B D I,k A D I,k F J T,k D O E,k O E K,k L M F,k L M I,k O E L,k B A I,k O E M,k A I L,k E A I,k G F L,k O E O,k G O R,k G R G,k K I F,k E D O]), ([N E I J,P L M Q,P J L O],[k A A A,k A A B,k A A D,k A A F,k A A J,k A A M,k A A O,k M E M,k O D M,k O D Q,k O E G,k D D I,k A A L,k F F T,k F G D,k B I G,k E D F,k E G M,k E Q L,k B D J,k G L K,k B I F,k O E I,k G G A,k G K A,k B D I,k E Q O,k F J T,k O E Q,k B Q S,k G E S,k L F M,k B Q R,k D O D,k D T L,k F M O,k F I J,k J M G,k E J B,k E A I,k G J L,k A I L,k B A I]),
  ([P L M Q,P J L O],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k O D M,k O D Q,k O E R,k D D I,k A A L,k F D D,k F F T,k F G D,k G I R,k K K I,k F O D,k K D M,k K G L,k G J A,k F E A,k F F L,k G E I,k E E T,k M E O,k K T D,k J F O,k F I F,k G R J,k I L A,k D L R]), ([P E I J,P J L O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k M E M,k O D M,k O D Q,k O E S,k D D I,k G I R,k F F D,k A A L,k F G D,k G J D,k G J B,k K E L,k G J A,k F F M,k F D G,k E E T,k F K A,k I S S]),
  ([P E I O,N J L M,P J L O],[k A A D,k A A J,k A A M,k O D Q,k O E S,k O E T,k A A L,k F D G,k O E I,k B K G,k F O Q,k G E A,k E G L,k B K F,k D M K,k G I J,k F M I,k M G A,k J L M,k E A I]), ([N J L M,P J L O],[k A A D,k A A J,k A A M,k M T S,k O D Q,k O E S,k O F A,k A A L,k D S B,k E S B,k F D G,k B D J,k F O D,k I E Q,k K K A,k B D I,k A B S,k B I G,k E D F,k F J T,k B I F,k I S M,k D M L,k D L A,k J M Q,k G O R,k A I L,k K I F,k E A G,k G F I]),
  ([P B D F,N I O Q,P D F G,P A B D,N A D I],[k A A J,k A A M,k F I J,k G O O,k A A L,k E J O,k L F M]), ([P G I O,N B D E,P M Q T,N A D I,P A B D,P E K L,N E J L,P F K L,P D G S,N M O T,N E I O],[k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k O E L,k B I E,k D S O,k F F F,k F G F,k E S E,k B T J,k A A L,k F F L,k E R M,k A B T,k D F B,k O D G,k G F I,k G J L,k L J K,k K J E,k D O K,k E A G,k B M G,k E J B,k D M D,k F M S,k F J J,k B M L,k J D O,k J M R,k K B T,k D M O,k O F D,k D T Q,k J O A,k M I J]),
  ([P F J M,N F I O,N D I J,N B D I,P J M O,N E G K,N A D I,P E F I,P F G I,N F J L,N F J K,N E I O,N B D O,N F I R],[k A A F,k A A M,k A A O,k K J Q,k F F T,k D Q I,k E B S,k L F F,k G O S,k G O Q,k E O A,k D K Q,k L A G,k I J A,k E Q R]), ([P B E G,N F J M,P M Q T,N O R T,N B D I,N D I J,P D G J,N E F K,P E K M,P K M O,N A D I,P E G I],[k A A J,k I J A,k G O R,k K I K,k D K L,k G F M,k I I T,k L M A,k E O O]),
  ([N F I O,N O R T,P M Q T,P D E F,P D E J,P B K L,N A D I,N E I O,P J M O,N B D I,P D G J,N E F K,P E G I,P F G I,N B D O,P J L M,P E K L,P G K L],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k F A M,k D E T,k D D I,k F F D,k F F L,k D E J,k O D Q,k F Q L,k G G B,k L A Q,k D F R,k I S O,k K G R,k K K D,k L A I,k L A M,k D E I,k G T A,k E E A,k G D I,k D S J,k O F F,k O F G,k D K Q,k E D F,k G O Q,k G R G,k G D O,k E B L,k I S K,k J D Q,k G E G,k E T L,k L M A]), ([N O R T,P D G J,P M Q T,P A B D,P D E J,P B K L,N A D I,N E I O,P J M O,N B D I,N B D O,P J L M,P E K L,P G K L,N B D E,N G I O,P F K L],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k E R S,k D E T,k D S O,k D D I,k F F D,k F F L,k O D G,k A B T,k G G B,k G K B,k D F R,k I S O,k K I G,k K J R,k K K D,k K T S,k K D R,k E E A,k D M D,k D M G,k O F I,k B F O,k G E S,k E Q I,k D O D,k D T L,k J D M,k F M O,k F J A,k E D F,k J M I,k O F G,k E Q R,k L G S])
]
private def rsT26 : List (List Lit × List Cid) := [
  ([P F I O,P O R T,P A B D,N F I J,P D F S],[k A A J,k A A M,k A A L,k G E S,k L G Q,k D T L,k F J A]), ([N A B E,P D F G,N E G J,N F I O,P J M O,N B D I,N D I J,N G I O,N L M Q,N E J L,N E F K],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k M E M,k B I J,k E S B,k D K L,k E S M,k F F I,k F F D,k E S E,k A A L,k F G D,k E R I,k I I T,k L A Q,k O D M,k G E O,k B G B,k D Q J,k F O D,k E Q D,k L A A,k G O S,k E O A,k G E K,k I J B,k E Q R,k I M T,k L M D,k D L D,k G E M,k K M M]),
  ([N E G J,N G I O,N L M Q,N B J L,N A D I,N D I J,N F I O,P J M O,N B D I,N E J L,N B D F,N G J L],[k A A E,k A A G,k B I J,k D T O,k E D G,k F B B,k F F D,k E R I,k A D I,k K F D,k L A K,k D O A,k O F L,k G O R,k G R G,k K I J,k A K A,k E E D]), ([N E F G,N F J R,N A D I,N D I J,N L M Q,N B G K,N F I O,N G J L,N B E F],[k A A E,k A A F,k A A G,k M E M,k E B L,k E B M,k F F D,k F G D,k L A K,k L F J,k E F F,k D L R,k A K K,k G R J]),
  ([P J R S,P F K Q,P E G J,P D E F,N D I J,N A D I,N L M Q,N B G K,N F I O,N G J L,N B E F,P E F J],[k A A F,k M E M,k G D K,k F G D,k O F O,k A L E,k J D Q,k G D Q,k L B L]), ([P A B E,P D E F,N G J M,P O R T,P E G J,N D I J,N A D I,N L M Q,N F I O,N G J L,N E F K,N F J K,N E J L,N B J L],[k A A E,k A A G,k A A M,k M E M,k G R G,k F D R,k F F I,k F F D,k A A L,k A K A,k E D Q,k I M Q,k L L B,k E E D,k K G T,k G D I,k G O Q,k E B S,k E D A,k G R K,k O F Q,k D F J,k F D Q,k L M D,k F F Q,k E T L,k L E S,k G D F,k D Q E]),
  ([N E F K,N F J L,N D I J,N B D I,N G J M,P O R T,P E G J,N A D I,N L M Q,N F I O,N G J L,N E J L,N B J L,N B D E],[k A A B,k A A E,k I J A,k D S F,k B R E,k F D R,k O F R,k D K L,k D K Q,k I I T,k K E T]), ([N A B E,N F J L,N D I J,N B D I,N A B F,N L M Q,N E I O,N B E F,N B E G],[k A A E,k A A G,k F A Q,k D K J,k D K R,k F D R,k F F D,k K K F,k K K L,k F A B,k K F K,k B M Q,k D L F,k I J B]),
  ([N E I O,N L M Q,P J M O,P J L M,P D I O,P A B D],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k M E M,k A Q B,k D D I,k E F J,k E S M,k F B B,k F D R,k F F I,k F F D,k A A L,k F G D,k A Q D,k G G B,k G K B,k G L J,k K K L,k B D J,k D E J,k F J L,k F O D,k K B O,k K D R,k K E B,k B K J,k B D I,k D E I,k A F Q,k F J T,k D S Q,k O F E,k A J J,k I T A,k B A I,k L I D,k A I L,k E A I,k O F J,k O F K,k A S L,k L A Q,k A I B,k O F M,k I J A,k K K B,k O F S,k B G K,k I O O,k K J T,k E E S,k A K F,k G R I,k O F T,k G R G,k I M O,k D L L,k K R G,k L E M,k F K K,k I S I]), ([P J L O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k O D M,k O D Q,k O E S,k O E T,k O F B,k D D I,k F F D,k F G F,k A A L,k F D R,k F F I,k D D R,k D F B,k G K B,k K D M,k B B S,k O G A,k B K G,k F O Q,k G E A,k K R Q,k K S M,k B K F,k D M K,k D S M,k F M I,k F G K,k F I E,k F I F,k J L T,k E F Q,k K B S,k K T D,k O A Q,k G I A,k F F L,k E A I,k O D L,k L A I,k J L O,k D T G,k J D L,k E T L,k E T O,k L M A,k G F M]),
  ([N A B F,N L M R,N B I O,N B F G],[k A A E,k A A F,k A A G,k A A K,k A A M,k M E M,k O G B,k D L I,k F F D,k F E Q,k F G D,k F D K,k L D T,k L L M,k J B S,k D R R,k I A S]), ([P E I O,P D E O,P O S T,P A B F,P B F I],[k A A J,k A A M,k A A L,k G E A,k K S L,k G O F,k F M J]),
  ([N A D I,P J M O,N B E F,N F I O,N D I J,P I L M],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k E B R,k F F D,k A A L,k D G D,k F D D,k F F B,k F G D,k F D K,k G G S,k D E D,k F D E,k L L L,k L L M,k F G B,k D R R,k E E T,k E T G,k I B R,k I M F,k I O D,k B D E,k F T I,k G G F,k G G I,k J L R,k B D I,k D J R,k I J B,k F J T,k I S T,k I B E,k F L Q,k O G D,k G R I,k E E M,k L A O,k F F S,k O G E,k K J M,k K J T,k E B T,k L E A]), ([N E I O,N D F G,N L M Q,N D I O,N B E F],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k F F D,k E J D,k A A L,k F D D,k F E Q,k F G D,k F D K,k D E D,k L L L,k L L M,k D E E,k F G B,k D R R,k E E T,k E K O,k B J S,k I M F,k I D D,k J E K,k K F F,k K J T,k D K J,k E B O,k E K F,k A B I,k L D T,k L E F,k F L Q,k B G Q,k J O J,k J A K,k B G O,k D S D,k D J E,k J A E,k F G T,k E I R,k K S K]),
  ([N B D F,N L M R,N D I O,N D F G],[k A A E,k A A F,k A A G,k A A K,k A A M,k M E M,k O G B,k D T K,k F F D,k F E Q,k F G D,k F D K,k L D T,k L L M,k J Q K,k E E T,k I L E]), ([N F G Q,N A B D,P E L R,P D F I,N B E I,N D F G],[k A A F,k A A K,k A A M,k M E M,k O G B,k A S G,k D O B,k F G D,k D F I,k F D K,k A S F,k G O B,k L L M,k F E S,k D J Q,k E K O,k F K O,k I O R])
]
private def rsT27 : List (List Lit × List Cid) := [
  ([P A D I,N B E F,N L M Q,P D F I],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k F F D,k A A L,k F D D,k F E Q,k F G D,k D F I,k F D K,k D E D,k F O D,k L L L,k L L M,k F E S,k D E E,k F G B,k D R R,k E K O,k E T G,k F O B,k E L R,k J G I,k O G G,k A Q A,k B J R,k B K G,k F O Q,k G A O,k A R J,k B J T,k B K F,k I D D,k E I R,k G J G,k O G I,k G O T,k I A L,k O G J,k L D T,k F S Q,k I B L,k G O B,k F K M,k F K Q,k I O R,k I T I,k D J Q,k K B K]), ([N B E F,N D I J,N F I O,N L M Q],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k E B R,k F F D,k A A L,k D G D,k F D D,k F F B,k F G D,k D F I,k F D K,k D E D,k F D E,k L L L,k L L M,k F E S,k F G B,k D R R,k E E T,k E K O,k E T G,k G G T,k I M F,k F A K,k I O D,k J F B,k O G K,k I B R,k O G F,k B D E,k F T I,k G G F,k G G I,k J L R,k B D I,k D J R,k I J B,k F F A,k F J T,k I S T,k I B E,k F L Q,k O G D,k G R I,k O G E,k E E M,k K J T,k K J M,k L E A,k E B T]),
  ([P A B I,P E F L,P E F I,P B E F,P A B D,P I L M],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k M E M,k O G B,k F F D,k A A L,k F E Q,k F F B,k F G D,k F A S,k F D K,k F L M,k F L Q,k L L M,k I Q O,k J B F,k E Q L,k L E F,k L E K,k I Q Q,k B G J,k E G B,k B F G,k F G I,k D K S,k D S L,k G O Q,k J G E,k F O A]), ([N F L M,P A B D,P A F I,N D I J,P E F I,P B E F,N L M Q],[k A A F,k A A K,k A A M,k A A O,k M E M,k O G B,k E Q D,k A A L,k F D D,k F E Q,k F G D,k F D K,k D E D,k L L L,k L L M,k G A B,k F G B,k D R R,k E T G,k F A K,k O G M,k A B D,k A B L,k I B E,k I J B,k G D B,k D L I,k L D T]),
  ([N A B F,P A B D,P F L M],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k M E M,k O G B,k A A R,k F F D,k A A L,k F G D,k F D K,k L L M,k D R R,k I A S,k I B L,k I S R,k J Q K,k F J T,k B D J,k B D I]), ([N A B E,N L M R,N B I O,N B E G],[k A A E,k A A F,k A A G,k A A K,k A A M,k M E M,k O G B,k D K S,k F F D,k F E Q,k F G D,k F D K,k K Q I,k L L M,k J B L,k D R R,k I A Q]),
  ([N L M R,N B D E,P I L M,P E F I,P B E F,N B I O,N B E G],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k M E M,k O G B,k O G R,k F F D,k E D F,k A A L,k F E Q,k F G D,k F D K,k G O Q,k L L M,k F O A,k F O D,k E E T,k J G E,k I K T,k D S L,k J O T,k K Q I]), ([P A B D,P B E F,P E F I,P D F I,P B F I,P A F I,N D I J,N L M Q],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k O G O,k F F D,k A A L,k F D D,k F G D,k F D K,k O G Q,k G A G,k L L L,k L L M,k A B L,k F L D,k B F L,k F G B,k E E T,k E K O,k E Q L,k F L Q,k E R Q,k J E E,k I Q B,k F G I,k O G S,k G F F,k L G A,k I L E,k F I L]),
  ([N A B E,N B I O,P B D E,N L M Q,N B E G],[k A A F,k A A K,k A A M,k A A O,k M E M,k O G B,k D K S,k O G R,k F D D,k F E Q,k F G D,k F D K,k L L L,k K Q O,k L L M,k F G B,k J A E,k D R R,k E I R,k I A Q,k G A T]), ([P A B I,P B E F,N L M Q,P E F I,P B D E,N A B D],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k F F D,k A A L,k F D D,k F E Q,k F G D,k D F I,k F D K,k D E D,k F L Q,k L L L,k L L M,k F E S,k G A B,k F G B,k D R R,k E K O,k E Q L,k F L O,k F A K,k I A L,k I Q L,k I Q Q,k J B D,k D J Q,k O I A,k K B K,k F K D,k F Q Q,k L G A,k I D S,k E Q D]),
  ([N A D E,N L M R,N D I O,N D E G],[k A A E,k A A F,k A A G,k A A K,k A A M,k M E M,k O G B,k D M J,k F F D,k F E Q,k F G D,k F D K,k K Q I,k L L M,k J O T,k D R R,k I B J]), ([N D I J,N F I O,N L M Q],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k O G L,k F F D,k A A L,k F D D,k F E Q,k F G D,k F D K,k D E D,k L L L,k L L M,k D E E,k F G B,k D R R,k E E T,k E K O,k E Q L,k E T G,k B Q K,k G A A,k F A K,k I D G,k I O D,k J F B,k K E R,k O G T,k D J R,k F T I,k F T K,k J G E,k D I Q,k O I B,k I B E,k G D B,k O I D,k G O J,k E F O,k J E E,k L D T,k G A G]),
  ([N B E F,N E I O,N L M R,N E F G],[k A A E,k A A F,k A A G,k A A K,k A A M,k M E M,k O G B,k E B O,k F F D,k F E Q,k F G D,k F D K,k L D T,k L L M,k K J T,k E E T,k I M F]), ([N E L M,N L M R,N B D I,P E F I,P D L M,N A D I],[k A A F,k A A G,k A A K,k A A M,k M E M,k O G B,k D R G,k E T A,k A A L,k F E Q,k F G D,k F D K,k D E D,k K Q K,k K Q I,k L L M,k K Q J,k E Q L,k E T G,k K F F,k O I F,k G O Q,k D K S,k I O Q,k F J R,k G M T,k A E I,k D Q G,k G A G,k L D T]),
  ([P B E F,N L M R,N B D I,P E F I,P D O S,P O S T,P E L M,N A D I],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k G O Q,k D D I,k F F D,k A A L,k F F T,k F E Q,k F G D,k F D K,k D E D,k G A D,k D G T,k L L M,k D D S,k O I E,k D R R,k E T G,k B B T,k I A Q,k G A A,k B D I,k I S Q,k F J T,k G M T,k D Q G,k I B T,k L D T,k G A G]), ([N F G Q,N B D E,P O S T,P D E O,P B F I,P E L O,N B E F],[k A A A,k A A B,k A A F,k A A K,k A A M,k M E M,k O G B,k E B O,k G B B,k A A L,k F G D,k D F I,k F D K,k D E D,k L L M,k F E S,k E T G,k B M E,k K F F,k B J Q,k G D T,k O G E,k I I I,k D L I])
]
private def rsT28 : List (List Lit × List Cid) := [
  ([N F I O,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A K,k A A M,k A A O,k M E M,k O G B,k O I E,k F F D,k B T J,k A A L,k D G D,k F D D,k F E Q,k F G D,k D F I,k F D K,k F M T,k F T G,k J F O,k J G L,k J D T,k D E D,k F D E,k G F S,k G F T,k J J T,k G G A,k F E S,k D E E,k J L Q,k F G B,k E E T,k E Q L,k G F G,k K E K,k B Q K,k F D A,k I O D,k K E R,k G G F,k G G I,k F F S,k O I G,k B M A,k F S D,k O I I,k I M F,k O I J,k L D T,k G D L,k K J T,k D I O,k O G E,k O G Q]), ([N B E F,N L M R,N E F I,P I L M,N M O S,P F L R],[k A A A,k A A D,k A A E,k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k D K K,k E B Q,k B S T,k F F E,k B T J,k A A L,k F D D,k F E Q,k F G D,k F D K,k K T F,k G J T,k G K A,k B E M,k F F S,k D R R,k E E T,k E K O,k O I F,k I M F,k B A D,k B K G,k K S L,k F O I,k G D L,k I I K,k B K F,k F K R,k D M A,k F M I,k J L R,k I L L,k G O I,k D J Q,k I A L,k K B K,k I T I]),
  ([N A B D,N L M R,P F O R,P F L R,N B F I,P D E I,N D F I],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k M E M,k O G B,k B S T,k D J F,k F F D,k A A L,k F E Q,k F G D,k F D K,k F S Q,k L L M,k J F T,k D R R,k E K O,k E Q L,k D J R,k I A L,k J F Q,k F T K,k O I D,k G O E,k F L D,k F L F,k I O T,k I T K,k D J Q,k K B K]), ([N L M Q],[k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k O I K,k F F D,k A A L,k F D D,k F E Q,k F G D,k D F I,k F D K,k B Q S,k D E D,k F Q A,k G B E,k G E S,k G I A,k L L L,k L L M,k F E S,k B Q R,k B Q M,k F G B,k D R R,k E E T,k E K O,k E Q L,k A E R,k I D G,k F Q E,k F D A,k B Q G,k G K D,k G K F,k B Q F,k O I L,k G A I,k K I S,k I M K,k J E K,k O I M,k G Q D,k O G Q,k I K T,k F L D,k F L F,k I Q B,k I T Q,k I B E,k F L Q,k O G R,k G O G,k F M M,k F M O,k J F Q,k J M F,k D S L,k K Q I]),
  ([N E I L,N A F I,P A B D,P F O R,N D F I,N I L M,P E G K],[k A A A,k A A B,k A A F,k A A G,k A A K,k A A M,k A A O,k M E M,k O G B,k O I O,k K G D,k K F J,k B I G,k F D D,k F G D,k F E D,k B G T,k L L M,k G J T,k O D R,k G S B,k F I T,k E A T,k J M L]), ([P F I L,P A B F,P A B D,P B E F],[k A A A,k A A B,k A A F,k A A K,k A A M,k A A O,k M E M,k O G B,k O I O,k A B F,k A A L,k F F T,k F G D,k D F I,k F D K,k D E D,k G K E,k L L M,k F E S,k B Q O,k E K O,k E Q L,k M E O,k F O T,k G E R,k B Q M,k B Q R,k F L E,k F O J,k I Q B,k J E E,k K F E,k E D I,k O I Q,k G D T,k K R O,k D S M,k F G K]),
  ([P A B F,P B E F,P A B D],[k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k O I O,k O I R,k A A L,k F D D,k F F T,k F G D,k D F I,k F A S,k F D K,k F E R,k D E D,k L L M,k F E S,k L L B,k D R R,k E E T,k E Q L,k M E O,k I D G,k I O D,k K E R,k A B L,k F Q A,k F L A,k F L O,k L F I,k I Q O,k I Q Q,k E O K,k E D I,k K T L,k L A O,k O G M,k F E D,k K F O]), ([P B E F,P A B D],[k A A A,k A A F,k A A K,k A A M,k A A O,k M E M,k O G B,k O I O,k O I S,k A A L,k F D D,k F F T,k F G D,k D F I,k F A S,k F D K,k A A T,k O G Q,k D E D,k L L M,k F E S,k A F I,k K T O,k E E T,k M E O,k D L J,k M I F,k G B D,k B D J,k F J L,k B D D,k I L L,k F J S,k G G G,k I O M,k K T L,k E O K]),
  ([N E I L,N I L M,N B E F],[k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k D R A,k E D M,k E R R,k A A L,k F D D,k F E Q,k F G D,k F D K,k A J Q,k F O Q,k L L L,k L L M,k K J L,k E T G,k K T L,k K F F,k B R J,k E B O,k B R I,k L D R,k E D A,k K G B]), ([P F G Q,N I L M,P A B D],[k A A A,k A A F,k A A G,k A A K,k A A M,k A A O,k M E M,k O G B,k O I O,k O I T,k A A L,k F D D,k F F T,k F E Q,k F G D,k D F I,k F D K,k F E R,k O J A,k D E D,k L L L,k L E F,k L L M,k F E S,k D E E,k E E T,k M E O,k F O O,k G D T,k B J S,k I M F,k B O K,k K T D,k G I G,k K T O,k E B Q,k G G T,k E J M,k K T K,k K T L,k G O T,k D B O,k F E D,k L B T,k E A B,k F E I,k G I T,k L L S,k D S M,k K D K,k F I F]),
  ([N I L M,P A B D],[k A A A,k A A D,k A A F,k A A K,k A A M,k A A O,k M E M,k O G B,k O I O,k O I T,k O J B,k A A L,k F D D,k F F T,k F G D,k D F I,k F D K,k O J A,k E B O,k D E D,k L L M,k F E S,k E Q L,k E T G,k F O O,k G D T,k B I A,k B E L,k G G T,k E J M,k G O T,k D T K,k J D L,k J F M,k K G L,k G E I]), ([P A B D],[k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k O I O,k O I T,k O J D,k A A L,k F D D,k F F T,k F E Q,k F G D,k E M G,k F D K,k F E R,k F Q O,k G G G,k G J F,k L L M,k L L B,k I D Q,k D R R,k E E T,k E K O,k E T G,k E A T,k I B R,k I M F,k I M K,k K F F,k B A J,k F O D,k D K J,k E B O,k J R A,k F K K,k L E F,k F E D,k K R K,k J O J,k J I D,k D S D,k I D L]),
  ([P I L M],[k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k O I O,k O J E,k A A L,k F D D,k F F T,k F E Q,k F G D,k E S E,k F D K,k F E R,k F Q O,k G D A,k G G G,k G J F,k G K E,k L L M,k L L B,k D R R,k E K O,k E Q L,k E T G,k M E O,k I B E,k I D D,k I E D,k J F B,k J G E,k J G I,k K F F,k F L Q,k F O Q,k D O M,k D I Q,k D J E,k I Q F,k F S L,k E I D,k L F I,k K K K,k K F Q,k F E D,k I Q E,k J I K,k E F O,k J A K,k L E F]), ([N E I L],[k A A A,k A A F,k A A G,k A A K,k A A M,k A A O,k M E M,k O G B,k O I O,k O J E,k O J F,k E R R,k A A L,k F D D,k F F T,k F E Q,k F G D,k D F I,k E S E,k F D K,k D E B,k K G E,k L L L,k L L M,k F E S,k B K Q,k D R B,k E I D,k E Q L,k M E O,k B K O,k I A J,k F T S,k J J T,k D J R,k F T J,k J G E,k D I Q,k E G Q,k I Q F,k K G D,k F L O,k F E D,k G B R,k G Q Q,k D M J,k D M O,k K Q F,k F S B]),
  ([P K M O],[k A A A,k A A F,k A A J,k A A K,k A A M,k A A O,k M E M,k O G B,k O J E,k O J F,k O J G,k A A L,k F D D,k F E Q,k F G D,k D F I,k D E D,k G F S,k G I T,k L L L,k L L M,k F E S,k B K A,k D J R,k E K O,k G A M,k B K F,k F T J,k D K T,k I J F,k J J I,k F K Q,k D J Q,k B D Q,k K B G,k B D O,k I T G,k D K F]), ([],[k A A A,k A A D,k A A F,k A A G,k A A K,k A A M,k A A O,k M E M,k O G B,k O I O,k O J E,k O J F,k O J G,k O J I,k A A L,k F D D,k F F T,k F G D,k D F I,k F D K,k F E R,k F E D,k D E D,k L L M,k F E S,k B K A,k D E E,k D R R,k E K O,k E T G,k M E O,k G A M,k G D T,k K R O,k B J T,k I A L,k B A D,k D I R,k F T S,k F S E,k J J T,k J F M,k D J R,k E J F,k F T J,k K T K,k J J G,k B Q K,k G G T,k D J L,k D O M,k L G Q,k I I K,k G O D,k F K F])
]

private def rupStepsT : StepTree := .node (.node (.node (.node (.leaf rsT0) (.node (.leaf rsT1) (.leaf rsT2))) (.node (.node (.leaf rsT3) (.leaf rsT4)) (.node (.leaf rsT5) (.leaf rsT6)))) (.node (.node (.leaf rsT7) (.node (.leaf rsT8) (.leaf rsT9))) (.node (.node (.leaf rsT10) (.leaf rsT11)) (.node (.leaf rsT12) (.leaf rsT13))))) (.node (.node (.node (.leaf rsT14) (.node (.leaf rsT15) (.leaf rsT16))) (.node (.node (.leaf rsT17) (.leaf rsT18)) (.node (.leaf rsT19) (.leaf rsT20)))) (.node (.node (.node (.leaf rsT21) (.leaf rsT22)) (.node (.leaf rsT23) (.leaf rsT24))) (.node (.node (.leaf rsT25) (.leaf rsT26)) (.node (.leaf rsT27) (.leaf rsT28)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_T : checkProof initClausesT origSpecsT rupStepsT = true := rfl

private def spF0 : List (OrigSpec) := [
  .m3F A B D E, .m3T A B D E, .m3T A B D F, .m1T A B D I, .m1F A B E F, .m1T A B E F, .m1F A B E G, .m1T A B E G,
  .m3F A B E I, .m3F A D E F, .m1T A D E G, .m3T A D F J, .m1T A D I J, .m1T A D J L, .m3T A E F G, .m3T A E F K,
  .m3F A E G I, .m3T A F G K, .m3T A F I K, .m3F A I J L, .m3F A I J O, .m3F A I K L, .m3F A I K O, .m3F A I L O,
  .m1T B D E F, .m2F B D E F, .m3F B D E F, .m3T B D E F, .m1F B D E G, .m3F B D E G, .m3T B D E G, .m2T B D E M
]
private def spF1 : List (OrigSpec) := [
  .m1T B D F G, .m2T B D F G, .m3F B D F G, .m3T B D F G, .m3F B D F I, .m1T B D F J, .m1T B D F K, .m3F B D F K,
  .m3F B D F O, .m3F B D G J, .m2T B D G K, .m1F B D K L, .m3F B E F I, .m3T B E F J, .m3F B G J O, .m3F B I J L,
  .m3F B I J O, .m3F B I K O, .m1F B I L O, .m3F B I L O, .m1F D E F G, .m1T D E F G, .m2F D E F G, .m2T D E F G,
  .m3T D E F G, .m2F D E F I, .m1T D E F J, .m1F D E F K, .m1T D E F K, .m2T D E F K, .m1T D E F L, .m1F D E F M
]
private def spF2 : List (OrigSpec) := [
  .m2T D E F M, .m2F D E F O, .m2F D E G I, .m1F D E G J, .m2F D E G J, .m2T D E G J, .m1F D E G K, .m1T D E G K,
  .m2T D E G K, .m2T D E G M, .m1F D E G O, .m2F D E G O, .m3T D E I J, .m3F D E I R, .m2T D E J K, .m2F D E J O,
  .m3F D E J O, .m2T D E K M, .m2T D E L M, .m1T D E L R, .m2F D F G J, .m3F D F G J, .m3T D F G J, .m1F D F G K,
  .m2T D F G K, .m3F D F G K, .m3T D F G K, .m3T D F G O, .m1T D F J K, .m2T D F J K, .m3T D F J K, .m3T D F J L
]
private def spF3 : List (OrigSpec) := [
  .m1F D F J O, .m2F D F J O, .m3F D F J O, .m2T D F K M, .m3T D F K M, .m3T D F K Q, .m2T D F L M, .m3T D F L M,
  .m2F D F L O, .m3F D F L O, .m1F D F L Q, .m1T D F L Q, .m2T D F L Q, .m1T D G I J, .m2T D G I J, .m2T D G J K,
  .m3T D G J K, .m2F D G J O, .m3F D G J O, .m3T D G J Q, .m2T D G K M, .m3T D G K M, .m1F D G K O, .m2T D G L Q,
  .m2T D I J O, .m3F D I J O, .m3F D I K L, .m1F D I L O, .m3F D I L O, .m1F D I L Q, .m3F D I L R, .m2F D I O R
]
private def spF4 : List (OrigSpec) := [
  .m3F D I O R, .m1F D I Q R, .m3F D I Q R, .m2F D J K L, .m3F D J K L, .m2T D J K M, .m3T D J K M, .m2T D J L O,
  .m2T D J L Q, .m3T D J L Q, .m1F D K L O, .m2T D K L O, .m1F D K L Q, .m3T D L O Q, .m2T D L O R, .m3T D L O R,
  .m2F D L Q R, .m3F D L Q R, .m3T D L Q R, .m1T D M O Q, .m3F D O Q R, .m2F E F G I, .m3F E F G I, .m1T E F G J,
  .m2F E F G J, .m1F E F G K, .m2T E F G K, .m3F E F G K, .m3T E F G K, .m3T E F G O, .m1T E F J K, .m3F E F J K
]
private def spF5 : List (OrigSpec) := [
  .m3T E F J K, .m3F E F J L, .m1F E F J O, .m2F E F J O, .m3F E F J O, .m1F E F K L, .m2T E F K M, .m2T E F O R,
  .m1T E G J K, .m2T E G J K, .m3T E G J K, .m1F E G J O, .m2F E G J O, .m3F E G J O, .m2T E G K M, .m3T E G K M,
  .m1F E I J L, .m2F E I J L, .m3F E I J O, .m1T E I J R, .m1F E I L O, .m3F E I L O, .m3F E I L R, .m3F E I M O,
  .m3F E I O R, .m3F E I Q R, .m1F E J K L, .m3F E J K L, .m2T E J K M, .m3T E J K M, .m1T E J K O, .m2F E J L O
]
private def spF6 : List (OrigSpec) := [
  .m3T E J O R, .m2T E K L M, .m3F E K L O, .m2F E K M O, .m2T E L O Q, .m1T E M O Q, .m3T E M O Q, .m3F E O Q R,
  .m2T F G I J, .m3T F G I J, .m2T F G I K, .m1F F G J K, .m1T F G J K, .m2T F G J K, .m3T F G J K, .m2T F G J L,
  .m3T F G J L, .m3T F G J M, .m1F F G J O, .m2F F G J O, .m3F F G J O, .m2T F G K M, .m3T F G K M, .m1F F G K O,
  .m2F F I J K, .m2F F I J L, .m3F F I K L, .m1F F I L O, .m3F F I L O, .m2F F I O R, .m3F F I O R, .m3F F I Q R
]
private def spF7 : List (OrigSpec) := [
  .m1F F J K L, .m2F F J K L, .m3F F J K L, .m2F F J K M, .m2T F J K M, .m3T F J K M, .m2F F J K O, .m1T F J L M,
  .m3T F J L M, .m2F F J L O, .m2T F J O Q, .m1F F K L M, .m2T F K L M, .m3T F K L M, .m2F F L O T, .m1F F L Q R,
  .m2F F L Q R, .m3T F M O Q, .m3F F O Q R, .m1T G I J K, .m1T G I J L, .m1F G I L O, .m3F G I L O, .m3F G I O R,
  .m1T G J K L, .m2F G J K L, .m1T G J K M, .m2T G J K M, .m3T G J K M, .m2T G J L M, .m1T G J L O, .m2F G J L O
]
private def spF8 : List (OrigSpec) := [
  .m3F G J L O, .m3T G J L O, .m1T G J L Q, .m2T G J O Q, .m3T G J O Q, .m2T G K L M, .m3T G K L M, .m2F G K M O,
  .m3T G K O R, .m3T G K O S, .m2T G K R S, .m2F G L O T, .m3F G L O T, .m1F G L Q R, .m2F G L Q T, .m3T G M O Q,
  .m3T G M Q R, .m1F G O Q R, .m3F G O Q R, .m3T G Q R T, .m2F I J K L, .m3F I J K L, .m1F I J K O, .m3F I J K O,
  .m1F I J L O, .m2F I J L O, .m3F I J L O, .m1F I K L O, .m2T I L O R, .m3T I L O R, .m2F I O Q R, .m2F I O R S
]
private def spF9 : List (OrigSpec) := [
  .m3F I O R S, .m1F J K L M, .m1F J K L O, .m2F J K L O, .m3F J K L O, .m1F J K L R, .m2F J K M O, .m3F J K M O,
  .m2F J K M Q, .m3F J K M Q, .m1F J K M R, .m3F J K M R, .m2F J L M O, .m1F J L M Q, .m1F J L M R, .m2F J L O Q,
  .m3T J L O Q, .m3T J L O R, .m2F J L O T, .m3F J L O T, .m2F J L Q R, .m3F J L Q R, .m3F J L R T, .m3T J M O Q,
  .m1F J O Q R, .m3F J O Q R, .m3T J O Q T, .m1T K L M O, .m3T K L M O, .m2T K L M Q, .m1T K L O Q, .m2T K L O Q
]
private def spF10 : List (OrigSpec) := [
  .m3T K L O Q, .m3T K L O S, .m2T K L R S, .m3T K M O Q, .m3F K O Q R, .m3F K O Q S, .m2F K O R S, .m3F K O R S,
  .m3T L M Q R, .m1F L O Q R, .m3F L O Q R, .m1T L O Q T, .m2F L O Q T, .m2F L O R S, .m1T L O R T, .m2F L R S T,
  .m2F M O R S, .m2T M Q R S, .m3T M Q R S, .m2T O Q R S, .m2F O R S T, .m3F O R S T, .k5 A B D E F, .k5 A B D E G,
  .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D E O, .k5 A B D E Q, .k5 A B D F G, .k5 A B D F J, .k5 A B D F K
]
private def spF11 : List (OrigSpec) := [
  .k5 A B D F M, .k5 A B D F Q, .k5 A B D G K, .k5 A B D G M, .k5 A B D I J, .k5 A B D I O, .k5 A B D J K, .k5 A B D K M,
  .k5 A B D L M, .k5 A B D L Q, .k5 A B E F G, .k5 A B E F K, .k5 A B E F M, .k5 A B E G K, .k5 A B E G M, .k5 A B E J K,
  .k5 A B E K M, .k5 A B F G K, .k5 A B F G M, .k5 A B F K M, .k5 A B G K M, .k5 A D E F G, .k5 A D E F M, .k5 A D E G K,
  .k5 A D E G M, .k5 A D E K M, .k5 A D E L M, .k5 A D F G K, .k5 A D F G M, .k5 A D F J K, .k5 A D F J M, .k5 A D F K M
]
private def spF12 : List (OrigSpec) := [
  .k5 A D G J K, .k5 A D G K M, .k5 A D J K M, .k5 A D L R S, .k5 A E F G K, .k5 A E F G M, .k5 A E F G Q, .k5 A E F J K,
  .k5 A E F J L, .k5 A E F K M, .k5 A E G J K, .k5 A E G K M, .k5 A E J K M, .k5 A E J L M, .k5 A E K L M, .k5 A F G J K,
  .k5 A F G K M, .k5 A F G L M, .k5 A F G M Q, .k5 A F K L M, .k5 A G J K M, .k5 A G K R S, .k5 B D E F G, .k5 B D E F J,
  .k5 B D E F K, .k5 B D E F L, .k5 B D E F M, .k5 B D E F Q, .k5 B D E G K, .k5 B D E G M, .k5 B D E I J, .k5 B D E I O
]
private def spF13 : List (OrigSpec) := [
  .k5 B D E J K, .k5 B D E J L, .k5 B D E J M, .k5 B D E K M, .k5 B D E O Q, .k5 B D E O R, .k5 B D F G K, .k5 B D F G M,
  .k5 B D F G Q, .k5 B D F I J, .k5 B D F I O, .k5 B D F J K, .k5 B D F K M, .k5 B D F L M, .k5 B D F M Q, .k5 B D F O R,
  .k5 B D G J K, .k5 B D G K M, .k5 B D G M Q, .k5 B D G O Q, .k5 B D J K M, .k5 B D J K R, .k5 B D J L M, .k5 B D J O Q,
  .k5 B D K L M, .k5 B D K O Q, .k5 B E F G M, .k5 B E F J K, .k5 B E F K M, .k5 B E G J K, .k5 B E G K M, .k5 B E J K M
]
private def spF14 : List (OrigSpec) := [
  .k5 B E K L M, .k5 B F G J K, .k5 B F G K M, .k5 B F G M Q, .k5 B F K L M, .k5 B G J K M, .k5 B G K R S, .k5 B G M R S,
  .k5 B K L O R, .k5 B K M R S, .k5 D E F G K, .k5 D E F G L, .k5 D E F G M, .k5 D E F G Q, .k5 D E F I J, .k5 D E F I K,
  .k5 D E F I O, .k5 D E F J K, .k5 D E F K M, .k5 D E F L M, .k5 D E F L Q, .k5 D E F M Q, .k5 D E F O Q, .k5 D E F O R,
  .k5 D E G J K, .k5 D E G J L, .k5 D E G K M, .k5 D E G M Q, .k5 D E G O Q, .k5 D E J K M, .k5 D E J L M, .k5 D E J L O
]
private def spF15 : List (OrigSpec) := [
  .k5 D E J O Q, .k5 D E J O R, .k5 D E K L M, .k5 D E K M R, .k5 D E L M S, .k5 D F G J K, .k5 D F G J L, .k5 D F G K M,
  .k5 D F G L M, .k5 D F G M Q, .k5 D F G R S, .k5 D F J K M, .k5 D F J L M, .k5 D F J L Q, .k5 D F J L R, .k5 D F J L T,
  .k5 D F J O R, .k5 D F K L M, .k5 D F K R S, .k5 D F L O R, .k5 D F L Q R, .k5 D F M R S, .k5 D F Q R S, .k5 D G J K M,
  .k5 D G J K R, .k5 D G J L M, .k5 D G J L R, .k5 D G J O Q, .k5 D G J O R, .k5 D G K L M, .k5 D G K M O, .k5 D G K M R
]
private def spF16 : List (OrigSpec) := [
  .k5 D G K M S, .k5 D G K R S, .k5 D G M O Q, .k5 D I L O R, .k5 D J K O Q, .k5 D J K O R, .k5 D J L O Q, .k5 D J L O R,
  .k5 D K L M Q, .k5 D K L O Q, .k5 D K L O R, .k5 D K L R S, .k5 D K M R S, .k5 D L Q R S, .k5 D M Q R S, .k5 E F G J K,
  .k5 E F G J L, .k5 E F G K M, .k5 E F G L M, .k5 E F G M Q, .k5 E F G R S, .k5 E F J K M, .k5 E F J K R, .k5 E F J L M,
  .k5 E F J L Q, .k5 E F J L R, .k5 E F J O Q, .k5 E F J O R, .k5 E F K L M, .k5 E F K O Q, .k5 E F K R S, .k5 E F L O Q
]
private def spF17 : List (OrigSpec) := [
  .k5 E F L O R, .k5 E F M R S, .k5 E G I O Q, .k5 E G J K M, .k5 E G J K R, .k5 E G J L M, .k5 E G J L Q, .k5 E G J L R,
  .k5 E G J O Q, .k5 E G J O R, .k5 E G K L M, .k5 E G K O S, .k5 E G K R S, .k5 E G M Q T, .k5 E G M R S, .k5 E J L M S,
  .k5 E J L O R, .k5 E J M R S, .k5 E K L M S, .k5 E K L O Q, .k5 E K L O R, .k5 E K L R S, .k5 E K M R S, .k5 E M Q R S,
  .k5 E Q R S T, .k5 F G J K M, .k5 F G J K O, .k5 F G J K R, .k5 F G J L M, .k5 F G J L O, .k5 F G J L R, .k5 F G J L T
]
private def spF18 : List (OrigSpec) := [
  .k5 F G J O Q, .k5 F G J O R, .k5 F G K L M, .k5 F G K O Q, .k5 F G K R S, .k5 F G M Q R, .k5 F G M Q T, .k5 F G M R S,
  .k5 F G Q R S, .k5 F I K O Q, .k5 F J K O Q, .k5 F J L O R, .k5 F J L R S, .k5 F J M R S, .k5 F J Q R S, .k5 F K L M Q,
  .k5 F K L M S, .k5 F K L O Q, .k5 F K L O R, .k5 F K L R S, .k5 F K M O Q, .k5 F K M R S, .k5 F L Q R S, .k5 F M Q R S,
  .k5 F Q R S T, .k5 G I J O Q, .k5 G I K O Q, .k5 G I L O R, .k5 G J K O Q, .k5 G J K R S, .k5 G J L O Q, .k5 G J L O R
]
private def spF19 : List (OrigSpec) := [
  .k5 G J L R S, .k5 G J M Q R, .k5 G J M R S, .k5 G J Q R S, .k5 G K L M S, .k5 G K L O Q, .k5 G K L O R, .k5 G K L R S,
  .k5 G K M O Q, .k5 G K M R S, .k5 G K Q R S, .k5 G L M O Q, .k5 G L Q R S, .k5 G M Q R S, .k5 G O Q R S, .k5 G Q R S T,
  .k5 J L Q R S, .k5 J M Q R S, .k5 J O Q R S, .k5 K L M O Q, .k5 K L M R S, .k5 K L Q R S, .k5 L Q R S T, .k5 M O Q R S,
  .k5 M Q R S T, .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F T, .k6 A B D E G I, .k6 A B D E I R, .k6 A B D E I T, .k6 A B D E J O
]
private def spF20 : List (OrigSpec) := [
  .k6 A B D E K L, .k6 A B D E O S, .k6 A B D F G I, .k6 A B D F G J, .k6 A B D F I T, .k6 A B D F O T, .k6 A B D G I T, .k6 A B D G J O,
  .k6 A B D G K L, .k6 A B D I O R, .k6 A B D I Q R, .k6 A B D I R S, .k6 A B D J O T, .k6 A B D L O T, .k6 A B D O R S, .k6 A B E F I T,
  .k6 A B E J O T, .k6 A B F J O T, .k6 A B G J O T, .k6 A B I J K L, .k6 A B I O R S, .k6 A B I R S T, .k6 A D E F I T, .k6 A D E I R S,
  .k6 A D E I R T, .k6 A D E J O T, .k6 A D F I R S, .k6 A D F J O T, .k6 A D F L O T, .k6 A D G I R S, .k6 A D G J O T, .k6 A D I O R S
]
private def spF21 : List (OrigSpec) := [
  .k6 A D I R S T, .k6 A E F G I T, .k6 A E F G O T, .k6 A E F I R S, .k6 A E F J O T, .k6 A E G I R T, .k6 A E G J O T, .k6 A E I O R S,
  .k6 A E I R S T, .k6 A E J L O T, .k6 A F G J O T, .k6 A F I O R S, .k6 A F I R S T, .k6 A I J K L O, .k6 A I J K M Q, .k6 A I J L O T,
  .k6 A I J L Q R, .k6 A I O R S T, .k6 B D E F G I, .k6 B D E F G T, .k6 B D E F I R, .k6 B D E F I T, .k6 B D E F M Q, .k6 B D E G I R,
  .k6 B D E G I T, .k6 B D E G J O, .k6 B D E I O R, .k6 B D E I R S, .k6 B D E J O T, .k6 B D F G I T, .k6 B D F G K L, .k6 B D F I R S
]
private def spF22 : List (OrigSpec) := [
  .k6 B D F I R T, .k6 B D F J O T, .k6 B D F L O T, .k6 B D G J O T, .k6 B D I J K L, .k6 B D I O R S, .k6 B D I R S T, .k6 B D J L O T,
  .k6 B D L R S T, .k6 B E F J O T, .k6 B E F L O T, .k6 B E F O R S, .k6 B E G J O T, .k6 B E I O R S, .k6 B E I R S T, .k6 B E J L O T,
  .k6 B F G J O T, .k6 B F G L O T, .k6 B F I O R S, .k6 B F I R S T, .k6 B F J L O T, .k6 B G I R S T, .k6 B G O R S T, .k6 B I J K L O,
  .k6 B I J K M O, .k6 B I J K M Q, .k6 B I J L O T, .k6 B I J L R T, .k6 B I O R S T, .k6 D E F G I T, .k6 D E F G J L, .k6 D E F G J O
]
private def spF23 : List (OrigSpec) := [
  .k6 D E F G O T, .k6 D E F J O T, .k6 D E F L O T, .k6 D E G J O T, .k6 D E G K M O, .k6 D E I O R S, .k6 D E I R S T, .k6 D E J K L O,
  .k6 D E J L O T, .k6 D E K M Q R, .k6 D F G J O T, .k6 D F G K M R, .k6 D F G L O T, .k6 D F I O R S, .k6 D F I R S T, .k6 D F J L O T,
  .k6 D F O R S T, .k6 D G I R S T, .k6 D G J L O T, .k6 D G O R S T, .k6 D I J K L O, .k6 D I J K M Q, .k6 D I J L O T, .k6 D I O R S T,
  .k6 D J O R S T, .k6 E F G J O T, .k6 E F I O R S, .k6 E F I R S T, .k6 E F J L O T, .k6 E F O R S T, .k6 E G I R S T, .k6 E G J L O T
]
private def spF24 : List (OrigSpec) := [
  .k6 E G K R S T, .k6 E G O R S T, .k6 E I J K L O, .k6 E I J K M Q, .k6 E I J L O T, .k6 E I J L R T, .k6 E I O R S T, .k6 E J K O Q R,
  .k6 E J O R S T, .k6 F G I R S T, .k6 F G J L O T, .k6 F G O R S T, .k6 F I J K L O, .k6 F I J K M Q, .k6 F I J L O T, .k6 F I O R S T,
  .k6 F J O R S T, .k6 G I O R S T, .k6 G J O R S T, .k6 I J K L O T, .k6 I J K L Q R, .k6 I J K L Q T, .k6 I J K L R S, .k6 I J K L S T,
  .k6 I J K M Q R, .k6 I J K O Q R, .k6 I J K O R S, .k6 I J K O S T, .k6 I J K R S T, .k6 I J L Q R T, .k6 I J L R S T, .k6 I J O R S T
]
private def spF25 : List (OrigSpec) := [
  .k6 I K O R S T, .j44 A G B D E F, .j44 A G B E D F, .j44 A G B F D E, .j44 A G D E B F, .j44 A G D F B E, .j44 A G E F B D, .j35 A G B D E F,
  .j35 A G D B E F, .j35 A G E B D F, .j35 A G F B D E, .j35 A I D B E G, .j35 A I E B D F, .j35 A I E B D G, .j35 A I E D F G, .j44 A J B D E G,
  .j44 A J B D F G, .j44 A J B E D G, .j44 A J B I D E, .j44 A J B I D F, .j44 A J B I D G, .j44 A J B I E F, .j44 A J B I E G, .j44 A J B I F G,
  .j44 A J D E B G, .j44 A J D F B G, .j44 A J D F E G, .j44 A J D I B E, .j44 A J D I F G, .j44 A J E F B D, .j44 A J E I B D, .j44 A J E I D G
]
private def spF26 : List (OrigSpec) := [
  .j44 A J E I F G, .j44 A J F I B D, .j44 A J F I E G, .j35 A J E B D G, .j35 A J I B D E, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I B F G,
  .j35 A J I D F G, .j35 A J I E F G, .j44 A K B D E F, .j44 A K B E D F, .j44 A K B F D E, .j44 A K B G D E, .j44 A K D E B F, .j44 A K D F B E,
  .j44 A K D G B E, .j44 A K E F B D, .j44 A K E G B D, .j44 A K F G B D, .j35 A K I B D E, .j35 A K I B D F, .j44 A L B D G J, .j44 A L B I G J,
  .j44 A L B I G K, .j44 A L D I G J, .j44 A L E I G J, .j44 A L E I G K, .j35 A L I B D F, .j35 A L I B D J, .j35 A L I B D K, .j35 A L I D F K
]
private def spF27 : List (OrigSpec) := [
  .j35 A L I D G J, .j35 A L I D G K, .j35 A L I E G K, .j35 A L I F G J, .j35 A L I F G K, .j44 A M B E E G, .j44 A O B I D F, .j44 A O B I D G,
  .j44 A O D I E F, .j44 A O D I E J, .j44 A O E I F G, .j35 A O I B D E, .j35 A O I B D F, .j35 A O I B D G, .j35 A O I B D J, .j35 A O I B D K,
  .j35 A O I B D L, .j35 A O I B D M, .j35 A O I B E F, .j35 A O I B E J, .j35 A O I B E K, .j35 A O I B E M, .j35 A O I B F J, .j35 A O I B G J,
  .j35 A O I D E F, .j35 A O I D E J, .j35 A O I D F J, .j35 A O I D F L, .j35 A O I D G J, .j35 A O I D J L, .j35 A O I E F G, .j35 A O I E F J
]
private def spF28 : List (OrigSpec) := [
  .j35 A O I E F K, .j35 A O I E F L, .j35 A O I E G J, .j35 A O I F G J, .j35 A O I I J K, .j35 A O I J L M, .j35 B I G D E F, .j44 B J D E F G,
  .j44 B J D F E G, .j44 B J D I E F, .j44 B J D I E G, .j44 B J E F D G, .j44 B J E I D F, .j44 B J F I D E, .j35 B J I D E F, .j35 B J I D E G,
  .j35 B J I D F G, .j35 B J I E F G, .j44 B K D F E G, .j44 B K D J E F, .j44 B K D J F G, .j44 B K E G D F, .j44 B K E J D F, .j44 B K E J D G,
  .j44 B K F G D E, .j44 B K F J D E, .j44 B K F J D G, .j44 B K G J D E, .j44 B K G J D F, .j35 B K F D E G, .j35 B K I D E F, .j35 B K I D E G
]
private def spF29 : List (OrigSpec) := [
  .j44 B L D E G J, .j44 B L D F E J, .j44 B L D F G J, .j44 B L D F G K, .j44 B L D I F K, .j44 B L D I G K, .j44 B L D J E K, .j44 B L D J F K,
  .j44 B L D J G K, .j44 B L E I D K, .j44 B L E J D K, .j44 B L F I D K, .j44 B L F J D E, .j44 B L F J D K, .j44 B L G I D K, .j44 B L G J D K,
  .j44 B L G J E K, .j35 B L I D E F, .j35 B L I D E K, .j35 B L I D F K, .j35 B L I D G J, .j35 B L I D G K, .j35 B L I D I K, .j35 B L I E F K,
  .j35 B L I E G J, .j35 B L I E J K, .j35 B L I F G K, .j44 B M J K D F, .j44 B O D I E F, .j44 B O D I E J, .j44 B O E I D K, .j44 B O E I D L
]
private def spF30 : List (OrigSpec) := [
  .j44 B O F I D G, .j44 B O F I D L, .j44 B O G I D L, .j35 B O D E K L, .j35 B O I D E F, .j35 B O I D E G, .j35 B O I D E J, .j35 B O I D E K,
  .j35 B O I D E L, .j35 B O I D E M, .j35 B O I D F G, .j35 B O I D F J, .j35 B O I D F K, .j35 B O I D F L, .j35 B O I D F M, .j35 B O I D G J,
  .j35 B O I D G K, .j35 B O I D G L, .j35 B O I D G M, .j35 B O I D J L, .j35 B O I D K L, .j35 B O I E F J, .j35 B O I E F L, .j35 B O I E F M,
  .j35 B O I E G J, .j35 B O I E K L, .j35 B O I F G J, .j35 B O I F G K, .j35 B O I F K L, .j35 B O I F K M, .j35 B O I G J L, .j35 B O I G K L
]
private def spF31 : List (OrigSpec) := [
  .j35 B O I I J K, .j35 B O I J K L, .j44 B Q D L E M, .j44 B Q D L G M, .j44 B Q D L K M, .j44 B Q L O D K, .j44 B R L O D L, .j35 B R I D F Q,
  .j35 B R I D J Q, .j35 B R I D L Q, .j44 D J E I F G, .j44 D J F I E G, .j44 D J G I E F, .j35 D J I E F G, .j44 D K E J F G, .j44 D K F J E G,
  .j44 D K G J E F, .j35 D K I E F G, .j44 D L E F G J, .j44 D L E F G K, .j44 D L E I F K, .j44 D L E I G J, .j44 D L E I G K, .j44 D L E I J K,
  .j44 D L E J F K, .j44 D L E J G K, .j44 D L F I E K, .j44 D L F I G J, .j44 D L F I G K, .j44 D L F J E K, .j44 D L F J G K, .j44 D L F J J K
]
private def spF32 : List (OrigSpec) := [
  .j44 D L G I E K, .j44 D L G I F K, .j44 D L G J E K, .j44 D L G J F K, .j35 D L F E G K, .j35 D L F E J K, .j35 D L F F G K, .j35 D L I E F K,
  .j35 D L I E G J, .j35 D L I E G K, .j35 D L I F G J, .j35 D L I F G K, .j35 D L I F J K, .j35 D L J E F K, .j35 D L J F G K, .j35 D L K I J K,
  .j44 D M E I F G, .j44 D M J K E F, .j44 D M J K E G, .j44 D M J K F G, .j44 D O E I F J, .j44 D O E I F M, .j44 D O E I G M, .j44 D O E I J L,
  .j44 D O E I K L, .j44 D O E I K M, .j44 D O F I E M, .j44 D O F I G J, .j44 D O F I K L, .j44 D O F I K M, .j44 D O G I E J, .j44 D O G I E M
]
private def spF33 : List (OrigSpec) := [
  .j35 D O E G K L, .j35 D O E J K L, .j35 D O F E G J, .j35 D O F E G M, .j35 D O F J K L, .j35 D O I E F G, .j35 D O I E F J, .j35 D O I E F K,
  .j35 D O I E F L, .j35 D O I E F M, .j35 D O I E G J, .j35 D O I E G K, .j35 D O I E J K, .j35 D O I E J L, .j35 D O I E K L, .j35 D O I E K M,
  .j35 D O I F G J, .j35 D O I F G K, .j35 D O I F G L, .j35 D O I F G M, .j35 D O I F J K, .j35 D O I F J L, .j35 D O I F J M, .j35 D O I F K L,
  .j35 D O I F K M, .j35 D O I G J L, .j35 D O I G J M, .j35 D O I G K L, .j35 D O I G K M, .j35 D O I I J K, .j35 D O I I J L, .j35 D O I J K L
]
private def spF34 : List (OrigSpec) := [
  .j35 D O I J K M, .j35 D O I J L M, .j44 D Q E G F M, .j44 D Q E O F J, .j44 D Q E O F L, .j44 D Q F J G M, .j44 D Q F J K M, .j44 D Q F K E M,
  .j44 D Q F L G M, .j44 D Q F L K M, .j44 D Q F O K L, .j44 D Q G J E M, .j44 D Q G J F M, .j44 D Q G J K M, .j44 D Q G J L M, .j44 D Q G L E M,
  .j44 D Q J L E M, .j44 D Q J L F M, .j44 D Q J L G M, .j44 D Q J O E M, .j44 D Q K L E M, .j44 D Q L O E M, .j44 D Q L O K M, .j35 D Q I E F G,
  .j35 D Q I E G J, .j35 D Q I E G K, .j35 D Q I F G L, .j35 D Q I F G M, .j35 D Q I J K L, .j35 D Q L J K M, .j35 D Q O E G M, .j35 D Q O E J M
]
private def spF35 : List (OrigSpec) := [
  .j44 D R E I L Q, .j44 D R E O G K, .j44 D R E O J K, .j44 D R E O J L, .j44 D R E O K L, .j44 D R E O L Q, .j44 D R F I L Q, .j44 D R F L L Q,
  .j44 D R F O E F, .j44 D R F O G K, .j44 D R F O J K, .j44 D R F O K L, .j44 D R F O L Q, .j44 D R G I L Q, .j44 D R G O F K, .j44 D R G O L Q,
  .j44 D R J L L Q, .j44 D R J O F G, .j44 D R J O F K, .j44 D R J O F M, .j44 D R J O G K, .j44 D R J O G M, .j44 D R J O L Q, .j44 D R K L E Q,
  .j44 D R K L F Q, .j44 D R L O L Q, .j35 D R I E L Q, .j35 D R I F J Q, .j35 D R I F L Q, .j35 D R I G J Q, .j35 D R I J L Q, .j35 D R L E O Q
]
private def spF36 : List (OrigSpec) := [
  .j44 D T F L L O, .j44 E J G I F G, .j44 E L F I G J, .j44 E L F I G K, .j44 E L F J G K, .j44 E L G I F K, .j44 E L G J F K, .j35 E L I F G J,
  .j35 E L I F G K, .j35 E L I F J K, .j35 E L J I J K, .j44 E M J K F G, .j44 E M K L F G, .j44 E O F I G J, .j44 E O F I G K, .j44 E O F I G M,
  .j44 E O F I J K, .j44 E O F I J M, .j44 E O F I K L, .j44 E O F I K M, .j44 E O F J K L, .j44 E O G I F M, .j44 E O G I K L, .j35 E O F J K L,
  .j35 E O G F J L, .j35 E O I F G J, .j35 E O I F G K, .j35 E O I F G L, .j35 E O I F G M, .j35 E O I F J L, .j35 E O I F K L, .j35 E O I F K M
]
private def spF37 : List (OrigSpec) := [
  .j35 E O I G J L, .j35 E O I G J M, .j35 E O I G K L, .j35 E O I G K M, .j35 E O I J K L, .j35 E O I J K M, .j35 E O I J L M, .j44 E Q F J G M,
  .j44 E Q F J K M, .j44 E Q F L G M, .j44 E Q F L J M, .j44 E Q F O G M, .j44 E Q G J F M, .j44 E Q G J K M, .j44 E Q G O F M, .j44 E Q J L F M,
  .j44 E Q J L G M, .j44 E Q J O F G, .j44 E Q J O F J, .j44 E Q J O F M, .j44 E Q J O G J, .j44 E Q J O G M, .j44 E Q K L G M, .j44 E Q K O F M,
  .j44 E Q K O G M, .j35 E Q I F K L, .j44 E R F K G M, .j44 E R F O G K, .j44 E R F O K L, .j44 E R F O K M, .j44 E R F O L M, .j44 E R G O F K
]
private def spF38 : List (OrigSpec) := [
  .j44 E R G O K M, .j44 E R J O F G, .j44 E R J O F M, .j44 E R J O G K, .j44 E R J O G M, .j44 E R J O G Q, .j44 E R K L F Q, .j44 E R L O G K,
  .j35 E R I F J Q, .j35 E R I F L Q, .j35 E R I G J Q, .j35 E R I G K M, .j35 E R I J L Q, .j35 E S O I O R, .j35 E T F O R S, .j35 E T I F J O,
  .j35 E T I F L O, .j35 E T I J L O, .j35 E T I O R S, .j44 F L G J J K, .j44 F O G I J L, .j44 F O G I K L, .j44 F O G I K M, .j44 F O G I L M,
  .j44 F O G J K L, .j35 F O I G J L, .j35 F O I G J M, .j35 F O I G K L, .j35 F O I G K M, .j35 F O I I J L, .j35 F O I J K L, .j35 F O I J K M
]
private def spF39 : List (OrigSpec) := [
  .j35 F O I J L M, .j44 F Q G J K M, .j44 F Q G O K M, .j44 F Q J L G M, .j44 F Q J L K M, .j44 F Q J O G L, .j44 F Q J O G M, .j44 F Q J O K M,
  .j44 F Q K L G M, .j44 F Q K O G M, .j44 F Q L O G K, .j44 F Q L O G M, .j44 F Q L O K M, .j35 F Q I J K L, .j44 F R G O K L, .j44 F R G O K M,
  .j44 F R G O L Q, .j44 F R J L K M, .j44 F R J O G K, .j44 F R J O G M, .j44 F R J O K M, .j44 F R J O K Q, .j44 F R J O L Q, .j44 F R J O M Q,
  .j44 F R K O G Q, .j44 F R L O J L, .j44 F R L O K Q, .j35 F R I G J Q, .j35 F R I G L Q, .j35 F R I J L Q, .j35 F T G O R S, .j35 F T I G J O
]
private def spF40 : List (OrigSpec) := [
  .j35 F T I G L O, .j35 F T I J L O, .j35 F T I K R S, .j35 F T I L R S, .j35 F T I O R S, .j44 G O I J J L, .j44 G O I J K M, .j44 G O J K K M,
  .j35 G O I J L M, .j44 G Q J L K M, .j44 G Q J O K L, .j44 G Q J O K M, .j44 G Q L O K M, .j44 G R J L K M, .j44 G R J O K M, .j44 G R J O M Q,
  .j44 G R J O O Q, .j44 G R K O M Q, .j44 G R L O K M, .j35 G R I J L Q, .j44 G T J L L O, .j44 G T L O O R, .j44 G T L O R S, .j35 G T I J L O,
  .j35 G T I L R S, .j35 G T I O R S, .j35 I O J J K L, .j35 I O J J K M, .j35 I O K J K L, .j35 I O L J K M, .j44 I Q L O J L, .j44 I R L O J K
]
private def spF41 : List (OrigSpec) := [
  .j44 I R L O J L, .j44 I R L O O Q, .j44 I S L O O R, .j44 I S M O O R, .j44 I T L O O R, .j35 I T R J L O, .j35 I T R O R S, .j44 J Q L O K M,
  .j44 J Q M O K M, .j44 J R L O K M, .j44 J R L O L Q, .j44 J S Q R K M, .j44 J S Q R L M, .j44 J T O Q L O, .j44 K R L M M Q, .j44 K R L O M Q,
  .j44 K R L O O Q, .j44 K T L O R S, .j44 L T R S M Q, .j35 L T O M R S
]

private def origSpecsF : SpecTree := .node (.node (.node (.node (.node (.leaf spF0) (.leaf spF1)) (.node (.leaf spF2) (.node (.leaf spF3) (.leaf spF4)))) (.node (.node (.leaf spF5) (.leaf spF6)) (.node (.leaf spF7) (.node (.leaf spF8) (.leaf spF9))))) (.node (.node (.node (.leaf spF10) (.leaf spF11)) (.node (.leaf spF12) (.node (.leaf spF13) (.leaf spF14)))) (.node (.node (.leaf spF15) (.node (.leaf spF16) (.leaf spF17))) (.node (.leaf spF18) (.node (.leaf spF19) (.leaf spF20)))))) (.node (.node (.node (.node (.leaf spF21) (.leaf spF22)) (.node (.leaf spF23) (.node (.leaf spF24) (.leaf spF25)))) (.node (.node (.leaf spF26) (.leaf spF27)) (.node (.leaf spF28) (.node (.leaf spF29) (.leaf spF30))))) (.node (.node (.node (.leaf spF31) (.leaf spF32)) (.node (.leaf spF33) (.node (.leaf spF34) (.leaf spF35)))) (.node (.node (.leaf spF36) (.node (.leaf spF37) (.leaf spF38))) (.node (.leaf spF39) (.node (.leaf spF40) (.leaf spF41))))))

private def rsF0 : List (List Lit × List Cid) := [
  ([P M R S,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A K,k A A O,k B G R,k B G S,k G E M,k G E O,k G E T,k E B T]), ([N D E J,P F I T,P R S T,N B D F,P G K L,N G K M,P D E F,P L Q R,N E F L,P J M Q,N B D E],[k A A G,k A A J,k A A K,k A A M,k B I F,k B M Q,k B M S,k B F E,k D J F,k A A L,k F O I,k B D K,k B D Q,k E A E,k E B D,k E B O,k B D L,k B D O,k F O B,k F L R,k A K K,k B R B,k D M D,k E F F,k B K A,k E M T,k E O B,k F K K,k D L J]),
  ([N A B E,N B E M,N G K M,P A B G,N B E K],[k A B E,k B J Q,k E J B,k A O M]), ([N B E F,N E J K,N F I O,N E F J],[k A A G,k A A O,k A E L,k B Q J,k B F T,k B Q O,k F S O]),
  ([P J K M,N B D J,N G K M,N D F G,N D I O,N E F J,P L O T,P F J O,N B D F,N F I O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A D T,k E B T,k D J F,k D J T,k D K E,k A A L,k E D F,k B O R,k D F A,k D J D,k F S O,k B G I,k D K F,k B O J,k G E E,k D O R,k D T O,k E K I,k D D E,k F L A,k F F R,k A G F,k B Q M,k E O D,k F E O,k E E B,k B J Q]), ([P D F L,N D F J,P R S T,N G K M,P B G J,P F L Q,P F L O,P L O T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A J G,k D M K,k D Q S,k E B T,k D K E,k A A L,k A J F,k E F G,k B I M,k D J D,k B G I,k B D Q,k E A E,k B K A,k B F Q,k B D O,k A K J,k D K B,k E O B,k F K K,k D L J]),
  ([N B D F,P D E F,N G K M,P R S T,N B D E,P L O T,N D F G,P D J O],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B I L,k B O E,k E B T,k D K E,k E A F,k B A I,k A A L,k D J D,k G E O,k B G I,k B F G,k B D K,k B D Q,k D O R,k E A E,k E B O,k D I R,k D J L,k B F Q,k B D L,k B D O,k E J M,k B O I,k F T D,k F T J,k D K B,k A K K,k D T M,k F E D,k D S S,k G F F,k B D R,k B R B,k D D B,k D D T,k D D E,k F B K,k G A L,k E L F,k B Q M,k F B G,k B M L,k F O G,k F O Q,k G F G,k E M R,k E M S,k B Q O,k D I M,k F B B,k G A R,k G F B]), ([P E G K,P F O T,P L Q R,P R S T,P B D F,P D L Q,N B D E,P G K L],[k A A J,k A A K,k A A M,k F K G,k A A L,k B D K,k E A E,k E B D,k E B O,k B D L,k A K J,k B M O,k A S K,k F B G,k F K T,k B I E,k A F G,k D L B,k D L A,k F J K,k G B A]),
  ([N J K M,P A E G,P B D F,P D F I,P D L Q,P L O T,P D E F,P F Q R,P R S T,P D E G,N D I Q],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A E A,k A K L,k B D B,k B D R,k E B T,k D K E,k D D T,k D F G,k A A L,k D R A,k D A T,k B G I,k F B F,k F I F,k B D Q,k D S K,k G E D,k E T L,k B D F,k B F Q,k D I M,k D I T,k B D O,k D Q Q,k A B M,k A E Q,k E D O,k D K B,k B E T,k E F D,k B E S,k D M B,k E T E,k A J K,k G A D,k D O A,k D D E,k G A L,k G A R,k A L F,k D L A,k E T F,k E E O]), ([N D F L,P F G K,P D L Q,P L O T,P R S T,P D Q R,N B D E,N G K M,P D L O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k F K Q,k E B T,k D J F,k D K E,k B T T,k A T T,k B A I,k A A L,k A T M,k D F A,k D J D,k B G I,k G E Q,k D I S,k B D K,k B D Q,k E A E,k E B D,k E B O,k F B D,k B F Q,k D I I,k B D L,k B D O,k A S J,k D K B,k B D D,k A Q B,k F J E,k E D O,k F L F,k A T Q,k F K D,k B M D,k G F I,k G F J,k A O O,k B L J,k B M K,k A O M,k B M T,k F A I,k A E A,k D Q O,k D R D,k A K R,k G F K,k B E I,k F F Q,k G E E,k E D K,k B E T,k D E K,k B E S,k F T S,k D Q R,k F A L,k G A L,k G A R,k A L F,k D L A,k A L G,k B J D,k D R E]),
  ([P F G K,N G K M,P D L Q,P R S T,P D Q R,N B D E,P L O T,P D L O],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k G F L,k E B T,k D K E,k A T T,k A A L,k A J I,k D G S,k D J D,k B G I,k G E Q,k B D K,k D S K,k E A E,k E B D,k B F Q,k D I I,k B D L,k A K J,k D K B,k B D D,k A E T,k A Q B,k F B J,k E D O,k F L F,k F K D,k B M D,k G F I,k D Q S,k E O T,k F T I,k A J B,k D J I,k G A I]), ([P B D F,N G K M,P D L Q,P R S T,N B D E,P L O T,N F K M,N F J K,P D F G,P B F G],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A D F,k A D S,k A S F,k E B T,k D K E,k A A L,k D F A,k D J D,k G E O,k B G I,k G E Q,k B D K,k B D Q,k D O R,k D S K,k E B R,k D Q M,k D I E,k B F Q,k D G G,k D G I,k B D L,k B D O,k D F T,k A T R,k D K B,k B D D,k E S Q,k B A D,k E R Q,k E S E,k E D O,k E L Q,k A J O,k B K R,k A O D,k D F G,k D F R,k B M T,k G E E,k E K K,k F A Q,k F A S,k D M L,k G D E,k G B T,k D L D,k A L F,k B J D,k A L G,k D R E]),
  ([N A B D,P J L O,P E F G,N F K M,N J O Q,N G I R,P L O T,N D I L,N D I J,N D J K,N B D E],[k A A A,k A A B,k A A F,k A A K,k A A O,k B E T,k G E L,k B J D,k B I D,k B I G,k B I I,k E B T,k B E S,k B G K,k D R E,k E T L,k D F A,k D G S,k G E O,k E D B,k D F Q,k F B E,k D F E,k D K B,k B L G,k F G Q,k E D R,k G B T,k D Q T,k F A S]), ([P D E F,N A D G,P E K L,P E F G,N B D J,N D I O,N F K M,N G J L,P F M O,P F K L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k F E G,k B D B,k B A A,k D J T,k D I O,k A O D,k D I J,k F F M,k A K K,k E T L,k F B E,k D F K,k B Q K,k F F R,k E E F,k E O D,k B J Q]),
  ([P A B F,P E G J,P J O T,N J O Q,N A I J,P B F G,N A D E],[k E G E,k E E A,k D F Q,k D S T]), ([P J L Q,N B D J,P R S T,P L Q R,P F K L,N F K M,P J O T,P B F G,P D E J,P F M Q,N B D E,P E K L,P E F G,P G K L,N G K M,P D F K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B F B,k B D B,k A T R,k G E I,k A A L,k B F A,k D O Q,k G D Q,k B D I,k B D Q,k D O R,k E A E,k E B R,k E D O,k B D O,k A D E,k A K K,k B A D,k B F F,k F A R,k D T R,k G B T,k F A T,k A E G,k B O R,k E I R,k G F R,k B I D,k B M F,k B M I,k F L D,k F O T,k D M G,k G F S,k B J T,k E O A,k E O E,k D L J,k F K M])
]
private def rsF1 : List (List Lit × List Cid) := [
  ([P J K M,P E F G,P L O T,N B D E,P R S T,N F K M,P B F G,N G K M,P D F K,P D J O],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k E B T,k D I A,k D K E,k E A F,k A A L,k B E G,k E A B,k E D F,k D I B,k D F A,k D G S,k D J D,k G D L,k B G I,k B F G,k B D Q,k E A E,k E B D,k E B R,k B E F,k D I E,k G E G,k B F Q,k B D O,k A K K,k F F Q,k F O B,k B A D,k B E T,k D K B,k B M Q,k F A R,k B E S,k D T F,k D T R,k G F Q,k D L K,k G F T,k B E L,k F O O,k B M I,k E T L,k D F K,k D T S,k G D E,k B O Q,k D L D]), ([N G K M,N B D E,P R S T,P L O T,P D L Q,P D Q R,P D L O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F M,k E B T,k D K E,k A A L,k A R L,k A S D,k B L Q,k B Q S,k B T E,k D B R,k D F S,k D F A,k D G S,k G E O,k B G I,k G E Q,k B D K,k D O R,k E A E,k A S B,k D I E,k B F Q,k D G I,k B D L,k G F O,k D K B,k B D E,k F F L,k A D E,k B O K,k E D O,k F K D,k G G A,k D F G,k E I T,k E L E,k E T L,k D I M,k B I D,k B M I,k B E T,k D T F,k E J M,k B E S,k F O O,k G F T]),
  ([N D E F,N E J L,P R S T,P F M Q,P L Q R,P F K L,N E G J,N B D E],[k A A G,k A A J,k A A M,k B M F,k B M I,k A T R,k B L I,k A A L,k F L D,k F O O,k E B R,k G E D,k G B T,k F M B,k D O B]), ([P G J L,P J L O,P L O T,N D J K,N B D E,P R S T,P D E F],[k A A D,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k B A Q,k D T S,k E B I,k G D E,k G B B,k D J T,k D K E,k A A L,k B F T,k E B S,k A J M,k B K Q,k B O Q,k D B O,k B D G,k B D Q,k E A E,k E B R,k B F G,k D S L,k B D O,k A K K,k G B F,k F S A,k F S D,k D D E,k E T K,k D L D,k D M L,k G F Q]),
  ([N F K M,P G J O,P J O T,N F G K,P E K L,N G J L,N D I O,P D E F,P F M O,P F K L,N A I O,P D J O,N D G K,N B I O,N F J L,N B D E],[k A A M,k F E G,k A K F,k A O D,k A D A,k B M T,k F A L,k F A S,k D M M,k D Q T,k B I S,k D L K,k E G B,k G F R,k B O D,k D B O,k D T I]), ([P F G J,P D E I,N F I O,N B D E,P E K L,N F J L,P F J O,P J O T,N F G K,P G J O],[k A A G,k A A O,k D T I,k G A O,k B F T,k B K J,k B O D,k D M J,k F A L,k B I G,k B M T,k D L A,k F L T,k A F G]),
  ([N B D E,P D L Q,P L O T,P R S T,P D Q R,P D L O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G G B,k B D B,k E B T,k D J T,k D K E,k A A L,k B F T,k D F A,k D G S,k G E O,k B G I,k D O R,k D S K,k E A E,k E B D,k E B O,k E B R,k G B D,k D I E,k B F Q,k B G J,k G B K,k F F K,k B M O,k F M T,k F S K,k E D O,k A T R,k D K B,k B B K,k A J O,k A O G,k B M K,k A R L,k B F G,k F K D,k B B J,k B B M,k B M Q,k G B J,k F E I,k D D T,k G E E,k B E T,k D T F,k B E S,k G G D,k G G E,k D E B,k D E D,k F S Q,k E D L,k G G F,k B B T,k F S D,k F T E,k D S R,k G G G,k B L E,k D B O,k D M R,k D M S,k G D G,k F S S,k B B R]), ([P D E F,P E F G,P D L Q,P L Q R,N D E M,N D E K,P B D E,P R S T],[k A A E,k A A G,k A A J,k A A M,k A A O,k A F O,k A F J,k D K G,k D O S,k D O T,k D J T,k A A L,k B F T,k G A M,k B D Q,k D S K,k E B R,k F J K,k B D O,k F S D,k F S E,k B K O,k A J D,k E J D,k B J F,k D M B,k E T G]),
  ([N F K M,N E J L,P D K L,P J O T,P D F G,P F K L,P B D E,P G J O,N B I O,N A I O,N G J L,N D E F],[k B R S,k F L D,k A O L,k D O D,k D R K,k A O K,k D Q K,k F A F,k A J A,k B K O,k B O K,k A I T,k E D S,k E E G,k D L Q,k B J E,k E O I]), ([N A B D,P F L O,P R S T,P L O T,P F G I,P D F G,N B D K,N D F K],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B J E,k B I O,k E B T,k D K E,k A A L,k D Q L,k D Q S,k B G I,k D S K,k G D G,k F G G,k B F Q,k E R I,k D K B,k F T Q]),
  ([N G J L,N F G J,P R S T,P L O T,P D L Q,P B D E],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B T D,k D B Q,k D F K,k D F L,k D F M,k D F O,k B D B,k E B T,k F R T,k D J T,k D K E,k A A L,k B F T,k B E S,k B D I,k G D Q,k D B I,k D F A,k D G S,k G E O,k B G I,k D O R,k D S K,k E A E,k E B D,k E B R,k E D O,k D F E,k B F Q,k A E T,k F O D,k B F G,k D F R,k A R D,k D K B,k E O S,k E R G,k G G J,k B R R,k G G K,k F F F,k F M O,k F S D,k F T E,k F T K,k A O A,k D R G,k F R O,k A M T,k B J J,k D L Q,k E O I,k G G L,k D K M,k D K S,k F D A,k B O J]), ([N F G J,P B D E,P L O T,P R S T,P D L Q],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G G M,k E B T,k A R F,k D K E,k D B O,k D F G,k D F J,k A A L,k B F T,k D F A,k D G S,k G E O,k B G I,k G D O,k D S K,k E B R,k D F E,k B F Q,k G E E,k A E T,k B A D,k A R D,k D K B,k E A O,k G D E,k E O S,k E R G,k B S F,k G G J,k D Q F,k B R M,k F L B,k A M B,k B R S,k F S D]),
  ([P G J L,N D E F,P B D E,P R S T,P L O T,P D L Q],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G G O,k E B T,k D K E,k A A L,k E B I,k G E O,k B G I,k B D K,k B D Q,k D S K,k E B D,k D J L,k B E Q,k G E E,k B D L,k B D O,k D J Q,k B M A,k D A E,k A E T,k A Q B,k E T S,k E I E,k F A B,k F L E,k D M B,k B R K,k E T G,k F T J,k E I D,k F R Q,k D K M]), ([N F K M,N E F G,P D L Q,P L Q R,P D K L,P R S T,N A B D,P F K L,N D F M,N D E F],[k A A J,k A A K,k A A M,k A L K,k A T J,k A I T,k B R S,k B G G,k F K G,k A A L,k A J D,k B J E,k A L I,k B D Q,k D S K,k E B D,k B J F,k E T B,k B D O,k E Q M,k E T G,k A E S,k D M B,k E Q E,k A B F,k B J I]),
  ([P B D K,P F L O,N D E F,P L O T,N G K M,N E F K,P D G J,P R S T,P D L Q],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k B M F,k B R S,k B D B,k E B T,k D K E,k A A L,k G G Q,k A S B,k B R F,k D J D,k B G I,k B D Q,k E B D,k D I O,k A S D,k A E J,k A L L,k B F Q,k B D O,k D S I,k A M J,k E Q O,k D K B,k E T G,k D M B,k A B F,k E F A,k B J I,k B K R,k D R I,k E T T]), ([N E F G,N A B D,P R S T,N D E F,P L O T,P D L Q,N G J L],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A F F,k B K B,k B R I,k B R J,k B R K,k B D B,k E B T,k D K E,k D I O,k A A L,k B F T,k A F E,k D B I,k D G S,k D J D,k G E O,k B G I,k E B M,k B D Q,k D S K,k E B D,k E B O,k B I L,k D I E,k D J L,k B F Q,k B R M,k B D O,k F S K,k A T R,k F T J,k D K B,k E A J,k E R M,k D Q S,k G A K,k G G R,k A K E,k B A S,k F M O,k A J T,k G G S,k B J E,k A K A,k F D G,k F G G,k A K B,k D M E,k E T T,k F R G])
]
private def rsF2 : List (List Lit × List Cid) := [
  ([N A B D,N D E F,P D L Q,P R S T,P B D E,P L O T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G G O,k G G Q,k B D B,k E B T,k D K E,k A A L,k B A A,k D I O,k G G T,k D G S,k D J D,k G E O,k B G I,k B D Q,k D S K,k E B D,k D I J,k B D I,k B E T,k D O O,k D S I,k E B A,k D F E,k D I E,k D J L,k B F Q,k B D O,k F M G,k A Q B,k E D O,k B E S,k A R D,k B B O,k D K B,k F L F,k B F G,k E R G,k F M K,k G B J,k A S B,k B L Q,k B T E,k E E Q,k E F Q,k E G F,k E L Q,k D R E,k D O F,k B K O,k B I Q,k A F Q,k F G R,k F O T,k F R K,k D Q K,k F A F]), ([N D E F,P D L Q,P B D E,P R S T,P L O T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G G O,k G G Q,k G I A,k B D B,k E B T,k D K E,k A A L,k B F T,k A R G,k B A A,k D I O,k D J D,k B G I,k B D Q,k D O R,k E B D,k E B O,k D I J,k E B A,k B F Q,k B D O,k E J J,k B R Q,k A Q B,k D K B,k E B G,k E A J,k F J B,k F J L,k F J D,k F R S,k D K M,k E T I,k F A D,k F I Q,k D O F,k E E K,k E E L,k B O D,k B O R,k F S K]),
  ([P A B D,P D L Q,P L Q R,P R S T,P B D E,P D E F],[k A A J,k A A M,k D K J,k A A L,k F R M,k D O R,k F J B,k E J J]), ([P G K M,N A B D,P F G J,P D L Q,P R S T,P L O T,P D G O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k E B T,k D K E,k A A L,k B F T,k D K A,k G E O,k B G I,k B D Q,k D S K,k E A E,k E B O,k G B D,k G B E,k B G F,k B F Q,k B D O,k F F K,k E D O,k B E D,k D K B,k A J O,k B I S,k B F G,k F S I,k B J D,k E Q Q,k G B J,k B A J,k D R T,k E R O,k G E E,k B K Q,k D R E,k E J E,k F J Q,k D M B,k B F A,k E T G,k G A J,k B J F,k F G M]),
  ([P E L M,P B D E,P R S T,P D E F],[k A A E,k A A G,k A A J,k A A M,k A A O,k G F A,k A Q R,k A A L,k B F T,k D K A,k D S K,k E B O,k E R A,k F L T,k F Q M,k D Q B,k G B A]), ([P D L Q,P D L R,P R S T,P L O T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k E B T,k D K E,k A L O,k B G M,k A T T,k A A L,k D F A,k D J D,k G E O,k B G I,k G E Q,k B G O,k B D K,k B D Q,k D S K,k E B O,k D F E,k B F Q,k D I I,k D I K,k E D E,k B D L,k B D O,k A R D,k D K B,k B D D,k E S Q,k A E T,k A S K,k A L Q,k E D O,k G G I,k B F G,k E O S,k E R G,k G G O,k G I B,k E L M,k E R A,k G I D,k G I F,k D D I,k A G S,k A R S,k B J F,k E B J,k D R F,k E T G,k F J O,k B F S,k D M B,k G I E,k E I F,k E J E,k B M B,k B K R,k A G F,k F K T,k F Q J,k D Q B,k G B A]),
  ([P E G K,P G K R,P B D E,P D E F,P R S T,P G K L],[k A A J,k A A K,k A A M,k E A Q,k G I F,k F R E,k A A L,k B G D,k D S K,k E B O,k B G E,k E R A,k E R F,k B B F,k F Q J,k B K I,k F L M,k G B A,k D M D]), ([N E G K,P D G J,N J O Q,N B I O,P B D E,N A B D,N D E K],[k A A D,k A A O,k A G F,k D I G,k B I S,k A E Q,k E R O,k D E F,k G B J,k E L O,k B S I]),
  ([P E G K,P B D E,P J K R,P L O T,P R S T,P D E F],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k E D K,k E B T,k D K E,k G D O,k A A L,k D J D,k G E O,k D S K,k E B O,k G I I,k D F E,k D J L,k A E T,k E R A,k A S K,k D A R,k A R D,k F K T,k E Q B,k E R G,k D K I,k D Q B,k B I T,k G B A,k A G G,k A T S,k F O J]), ([N F I T,P B D K,P G J O,N A I O,P D E F,P A D E,N G I R,N G L M,N E F J,P L O T,P J L O],[k A A A,k A A B,k A A G,k A A K,k A A M,k B A O,k B E T,k G A R,k E B T,k D J J,k A A L,k G A Q,k B E S,k D D E,k D B I,k B A E,k D B S,k G B F,k E E E,k E O O,k D L S]),
  ([N F J L,N G K M,P D E F,P A D E,N B I L,P G K L,N A I O,P G J O,P D E G,P D K L,P B D K,P F J O,P J O T,N G I R,P L Q R,N E F J],[k A A M,k E O L,k D D F,k D L R,k G B T,k E D T,k E O O,k D R Q,k D L S,k D B O,k E E E]), ([N G K M,P J L O,P L O T,P D E F,N F I O,N G I O,N B I L,N A I O,P G J O,P F J O,N G I R,N E F J,N A B D,P B D E,N D G M,N E G K],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A K,k A A M,k B E T,k A K A,k B I T,k A O O,k B S I,k E B T,k B B B,k D E I,k D J T,k D K E,k B E S,k B J E,k A O M,k D B I,k D F A,k B G I,k D Q T,k E O S,k B F Q,k B K G,k D K B,k G I L,k G I M,k D M D,k F S A,k F S Q,k A M D,k D A G,k D B O,k E B I]),
  ([P F J L,N D G J,P L O T,P D E F,P B D E,N F I O,N G I O],[k A A E,k A A F,k A A G,k A A K,k A A M,k A A O,k D J T,k D K E,k D A E,k F S Q,k B G I,k D A G,k G E E,k E B I,k F S A,k D B O,k D O S]), ([P F G J,N F J L,P D K L,N A B D,N A I O,P F J O,N D G J,N F G K,P J Q R,N F I R,N B I O,P G J O],[k A A O,k G A J,k E S I,k F G L,k B J R,k B J E,k E K D,k E O L]),
  ([P B D E,P D E F,N A B D,N F I R,N G I R,P L O T,N D L Q,P J K R,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A D I,k G I K,k E D K,k B D B,k E B T,k D B L,k D J T,k D K E,k G D O,k A A L,k B F T,k B G D,k D B I,k D F A,k G E O,k B G G,k B D F,k A S M,k B A E,k D O R,k D S K,k D E J,k D I E,k E D O,k A E Q,k A E T,k B B E,k A T R,k D Q D,k B F G,k E L M,k E O S,k E R M,k D D I,k A G F,k G I J,k E R J,k B I S,k D A E,k D A J,k G I Q,k E R S,k G E E,k B T K,k B T M,k B T O,k G I O,k G B F,k B F A,k B E S,k F S K,k G I R,k D B O,k D O S,k F S D,k A I T,k A O D,k B J E,k B K G,k E O O,k E E E,k D L S]), ([N F G J,P J Q R,N G I R,N A B D,N B D E,P L O T,P J L O,P R S T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B I G,k B D B,k E B T,k D B O,k D F G,k D F J,k A A L,k B F T,k B D I,k E A D,k D F A,k G D O,k B D Q,k E A E,k E D O,k B J A,k B D O,k A K K,k F F Q,k B F F,k D R D,k G G E,k G F Q,k F A S,k F S R,k F K L])
]
private def rsF3 : List (List Lit × List Cid) := [
  ([P F K M,P D F J,N B I O,N A B D,N D I O,N J O Q],[k A A G,k A A O,k B F T,k F T E,k F F F,k E R J,k B I O]), ([P D F G,N E F G,N J O Q,P F G J,P J O T,N D I L,P G K L],[k A A O,k D T I,k F B J,k G B J,k D B R]),
  ([N F J L,P D E F,N F I R,N A B D,N G I R,N B D E,P L O T,P R S T,N L R S],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k B I E,k B I G,k B I I,k D G K,k B D B,k E B T,k D K E,k B G M,k D G J,k A A L,k B E B,k G D Q,k D F A,k D G S,k D J D,k G E O,k B G I,k B F D,k D S J,k B D I,k E A E,k E D K,k F A L,k D F E,k B F Q,k B E S,k E D O,k A K K,k D K B,k B F G,k F B E,k F B G,k B F A,k F G T,k B J J,k D E K,k G I T,k A I Q,k E L R,k G J B,k A I J,k B I L,k D Q R,k A R T,k F T S,k G B J,k B T E]), ([N G J O,P D J L,P L O T,N A B D,N E G K,N B I L,P B E G,N J O Q],[k A A K,k A A O,k D E F,k G B J,k E Q F,k B L J,k D I O,k E E O,k D R E]),
  ([P D E F,N A B D,P R S T,P L O T,N F I R,N G I R,N L R S,N D L Q],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B D B,k E B T,k D B L,k D J T,k D K E,k B G L,k A A L,k B F T,k D J D,k G E O,k B G G,k B F R,k A S M,k D S K,k E A E,k G D S,k D F E,k B F S,k A E T,k A K K,k B D F,k D I L,k E D O,k G I S,k B F G,k A A R,k B I E,k B I I,k G J D,k F B G,k F S Q,k G A L,k B J L,k F G Q,k G J E,k E S F,k D D T,k D E B,k F F Q,k G E E,k G G E]), ([N E G I,N D E F,N G I O,P F K L,P E F I],[k A A F,k A A G,k A A K,k A A O,k D D S,k A M B,k D K E,k B F T,k G D R,k F S D,k B A D,k B R S,k F L B]),
  ([P G J L,P J L O,P E G I,P B D E,P L O T],[k A A M,k E A O,k G D E,k B S F,k D Q F]), ([N E G J,N G J L,P R S T,N D E K,N D E F,P F K L,N A B D],[k A A F,k A A G,k A A J,k A A M,k A A O,k B S G,k F L D,k D K E,k A A L,k B F T,k A F B,k A F L,k B R S,k D S K,k E B R,k B I O,k F S D,k E R I,k D Q L,k F S S,k G D G,k B B S]),
  ([N F J L,N E F K,P E J O,P J O T,N A B D,P D K L,N D F J,N E I R,P L Q R,P F J O,P J Q R,P G M Q,P F G M,P E G K,P G K L],[k A A O,k B T L,k A M G,k F L A,k F R K,k D R G,k F R F,k B J I,k F G D,k D L Q,k B J E,k E O I]), ([P F K M,N G J L,N D E F,N A B D,N B I O,P G J O,N E I R,N F I O,P E J O,P J O T,P J Q R,N D E G,P L O T,N D I O,N J O Q,N G J Q,N E I O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A K,k A A O,k B A R,k B S G,k B F I,k G J A,k E B T,k D J T,k B F T,k F S R,k F T E,k D O D,k B G K,k B I M,k D B I,k D J D,k G E O,k F M O,k E A G,k A T G,k E D B,k D J L,k B R I,k B R K,k D Q S,k D K B,k F S K,k B L J,k G J K,k F S Q,k D A G,k D M M,k D Q T,k B K R,k B I T,k E T T,k F G F,k F R G]),
  ([P F J L,N F L Q,N A B D,P L O T,N B E F,N G J L,P J L R,P J L O,N F I O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A K,k A A O,k D T O,k E A K,k E B T,k D J T,k G A G,k B I M,k G E O,k F S Q,k D Q S,k D J L,k D A G,k F G F,k E L J,k B I T]), ([N D F J,P J O T,P G J O,P E J O,P D K L,N D E F,P F K L,N B I O,N A I O,N G J L,N F K M,N A B D,N E I R,P L Q R,N F J L],[k A A K,k A A M,k A T J,k B I D,k A I O,k B T L,k B R T,k A J E,k B T T,k F R K,k A I T,k E S D,k G G K,k B J E,k B T B,k E O I,k E A G,k D L Q,k B J I]),
  ([P F G J,P D F J,N B I O,P G J O,N A B D,P J O T],[k A S A,k D T I,k A R T,k B I L,k D Q R]), ([P J L O,P G J O,N D E F,N A B D,N E I R,P L O T,P R S T,N L R S],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k B I D,k B E T,k B D B,k E B T,k D J T,k D K E,k B G L,k E B S,k A A L,k G I A,k B E S,k E B M,k D B I,k D F A,k D G S,k B F G,k A Q F,k D O R,k D S K,k E A E,k E B O,k E B R,k G D S,k D B L,k B R M,k A E T,k G J G,k E O S,k G J I,k D I Q,k G J J,k B F A,k A O L,k D Q G,k F R I,k A O K,k G J L,k A T J,k B R S,k B R T,k E Q E,k F R G,k G J M,k G J O,k G J Q,k A I D,k D F K,k G G K,k F O D]),
  ([P G J O,N A B D,P L O T,N D E F,N E I R,P R S T,N L R S],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B I D,k G J R,k E B T,k D K E,k B G L,k A A L,k G I A,k B A R,k G E O,k B G I,k B D K,k D S K,k E A E,k G D S,k D B L,k D J L,k G E E,k A Q D,k A E T,k A K K,k D A E,k D F G,k E Q A,k E T S,k F B I,k F L E,k B I T,k F R G,k B I L,k B R K,k F G F,k F T J,k D Q S]), ([P G J L,N D E F,P L O T,N A B D,N E I R,N E I L,P F G J,N D I L,P D G J,N B I L],[k A A A,k A A B,k A A F,k A A G,k A A K,k A A O,k E B I,k F L E,k F B I,k E T S,k E Q A,k E B T,k D K E,k B R K,k B I L,k B I T,k G E O,k B G I,k D J L,k B E Q,k F T J,k D J Q,k D Q S,k F R G,k F G F])
]
private def rsF4 : List (List Lit × List Cid) := [
  ([N F L Q,P E J O,N E I R,N E F G,N A B D,P L O T,N G J L,P J L R,N F I O,N D F L,N D E F],[k A A A,k A A B,k A A F,k A A K,k A A O,k D A A,k B R K,k B S A,k E B T,k B E R,k B T T,k F G G,k D B I,k G E O,k B E T,k D R I,k B J E,k D J L,k B E S,k B J I,k G J M,k D L Q,k F S T,k E O I,k F R K]), ([N D F G,P D G J,P L O T,N F I O,N G K M,N A B D,N E I R,P J Q R,N D E F,N G J L,P J L R,N J O Q,N B I O,N E I L],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A K,k A A O,k B T E,k B I L,k A F B,k B R Q,k E B T,k D J S,k D J T,k B E R,k B S I,k D B I,k D F A,k D J D,k G E O,k B G I,k B E T,k F L F,k D J L,k B F Q,k B E S,k B R K,k D K B,k F T D,k F T J,k D Q R,k D Q S,k A F I,k B S Q,k G K A,k F R G,k A O B,k E T T,k G J K,k B I S,k B K R,k A M R,k F S Q,k G A R,k E L J,k B S M,k D L O,k D R O,k E E R]),
  ([N A B D,P D L R,P R S T,P L O T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G I G,k E B T,k D K E,k A L O,k B G M,k A T T,k A A L,k A L S,k B J G,k D F A,k D G S,k D J D,k G E O,k B G I,k G E Q,k B G O,k B D K,k B D Q,k D S K,k E A E,k E B D,k E B O,k E B R,k D R F,k E T D,k D I E,k D I I,k D I K,k E D E,k B D L,k B D O,k A K J,k E Q O,k E Q R,k E Q S,k A E S,k B D D,k E S Q,k B F S,k A Q B,k D R M,k D R T,k D S B,k E D O,k G J F,k B F G,k B I D,k G J S,k E O S,k B B A,k D A J,k D F Q,k G B J,k D I T,k G I J,k G J T,k D I M,k D I Q,k B E T,k G K B,k B E S,k E L Q,k F B J,k B I O,k B I Q,k B L Q,k D G A,k E E Q,k F Q T,k D R E,k D Q K,k F G R,k F A F,k F R K]), ([P E J L,P D E I,P A B D,P B F G,N G J L,P L O T,N E I O],[k A A E,k A A G,k A A K,k D J T,k D I O,k F O D,k D T F,k F R R,k D F K,k D K M,k E L E]),
  ([N G K M,P E J O,P A B D,N D E F,P R S T,N G J L,P L O T,N B D F,N F G M,N F G K],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A S B,k B R K,k B Q S,k E B T,k D F S,k D K E,k D I O,k A A L,k B O K,k D F A,k D G S,k G E O,k B G I,k A Q O,k B E T,k E B D,k D I E,k B F Q,k B E S,k A Q A,k D K B,k F A A,k G K E,k F A F,k A G Q,k D K O,k A G O,k B M I,k D L K,k F O O,k G F T]), ([N B D E,P G J O,N E G K,P R S T,P F M Q,P L Q R,P F K L,N D E F,N E J L],[k A A J,k A A M,k B M K,k G G D,k A A L,k F E I,k E A E]),
  ([P G K M,P D F G,P D K L,N D E F,N E I R,P F K L,P J O T,N G J L,P A B D,P R S T,P F M Q,P L Q R,P E F G,P K M R],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A O,k D T J,k F R J,k G B L,k B D B,k D I O,k A T T,k A A L,k G B G,k B F A,k B D I,k A R I,k D O R,k D S K,k E B R,k F R K,k E D O,k B R O,k G B M,k G J G,k D T I,k G K G,k D K K,k G G K,k B S F,k F S R,k F R I]), ([P B D E,N E J L,N G K M,N J O Q,P A B D,P G K L,P D K L,N D E F,P D F G,P F K L,N F K M,P J O T,N B I O,N A I O,N G J L],[k A A D,k G G K,k D I G,k D F Q,k A D A,k D K T,k E G A,k B O K,k F A F]),
  ([N B D E,N G K M,N D E F,P R S T,N G J L,P L O T,P A B D,N F G M,N F G K],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A O,k A D J,k B M I,k B D B,k E B T,k D K E,k D I O,k G K F,k G E O,k B D I,k D I E,k E D O,k F O T,k B F G]), ([P D F G,N E I R,P A B D,P L O T,N D E F,P R S T,N G J L,P K M R],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B D B,k E B T,k B A A,k D J T,k D K E,k D I O,k A A L,k D B I,k D G S,k D J D,k G E O,k D I J,k B G I,k B D I,k B E T,k E B A,k A Q F,k D O R,k D S K,k E A E,k D I E,k D J L,k B F Q,k E D O,k B E S,k A K K,k B B O,k D K B,k B F G,k F B J,k F E T,k B R I,k G K I,k A S B,k B Q S,k G K K,k G K J,k F O D,k G K E,k D F K,k E T I]),
  ([P E J L,N D F G,N D E F,P A B D,N A I J,N G J L,P L O T,N E I R,N E I O],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A K,k A A O,k E B T,k B A A,k D J T,k D K E,k D I O,k D J D,k D I J,k F O D,k B G I,k D O G,k F R R,k A Q B,k D A G,k B F Q,k E F T,k D K B,k A D R,k F R K,k G B G,k B O R,k B Q S,k F A D,k F L F,k D K M,k B M D]), ([N G K M,P E F J,P J O T,P A B D,P G K R,N J O R,N E I L,P G K L,N D G K,N D F G],[k B O R,k B T E,k F L F,k F T S,k E E D,k D O A]),
  ([P G K M,P F G J,N E I O,N D E F,N F I O,N J O Q],[k A A G,k A A O,k B F T,k G B J,k F S K,k F M G,k B R I]), ([N E I R,N D E F,P A B D,P R S T,N G J L,P L O T,P K M R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G K L,k B D B,k E B T,k B A A,k D K E,k D I O,k A A L,k B F T,k B T B,k D F A,k D J D,k G E O,k D I J,k B D I,k B E T,k D O O,k A Q F,k E B O,k D J L,k E D O,k B E S,k A Q B,k G K M,k B F G,k A Q I,k G K Q,k B T E,k F L F,k B M D,k B R K,k E G A,k F T D,k B S L,k F A G,k F S O,k B O R,k B R R,k E E D,k D O A]),
  ([N G K M,N D E F,P A B D,P R S T,N G J L,P L O T,P E J O,N A E G,P E F J,N D G K,P G K R],[k A A A,k A A B,k A A E,k A A J,k A A K,k A A M,k G F A,k B L J,k B K R,k B O R,k D A O,k B D B,k E B T,k D A L,k E B F,k D I O,k A A L,k B G Q,k F R E,k A B I,k G K R,k D G S,k B E T,k D O O,k G E B,k E B D,k G D T,k B E S,k E G D,k D M F,k A Q A,k A Q E,k F A T,k G K O,k A I G,k E E G,k F B Q,k G K F]), ([N D E F,N G J L,P A B D,P R S T,P L O T,P K M R],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G K R,k B D B,k E B T,k B A A,k D J T,k D K E,k D I O,k A A L,k B F T,k D B I,k D G S,k D J D,k D I J,k B D I,k B E T,k E B A,k E B M,k B D Q,k D O R,k D S K,k E B D,k E B O,k E B R,k E D O,k B E S,k A O T,k B R M,k B D O,k A Q B,k B F G,k A Q Q,k G J G,k D O F,k D R M,k D T D,k A B Q,k E F M,k E I J,k A E K,k B M M,k F A D,k F A E,k F D E,k B L I,k B Q A,k B Q B,k B Q D,k A O J,k F O B,k E D K,k F O D,k E A R,k G F E,k B M B,k B B S,k G K S,k G B J,k G K Q,k B L O,k B T B,k E J I,k G G K,k F S S])
]
private def rsF5 : List (List Lit × List Cid) := [
  ([N F K M,N B D E,N G J L,P G J O,P E K L,P D E F,P J O T,N D I O,N D G K,P F M O,P F K L,N A I O,N F G K,N B I O,N F J L],[k F E G,k G G F,k A O D,k A J R,k B M T,k A J S,k F A S]), ([P D F G,P G J O,P K M R,N G J L,P R S T,N D G K,N F G K,P A B D,P G L O,P L O T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B B K,k D T K,k G D A,k G K T,k E B T,k A A L,k B F T,k B B J,k A R O,k B E S,k D F A,k D G S,k G E O,k D O R,k D S K,k E A E,k E B R,k D T I,k D I E,k D B O,k A T R,k D K G,k D S Q,k G L A,k F S D,k F T O,k D S L,k G D G]),
  ([N B D E,N F G K,N F I O,P E K L,P F G J,P G J O,P J O T,N F J L,N E I J],[k A S A,k B M M,k A R T,k G G G]), ([P G K M,N G J L,P A B D,P K M R,P R S T,P L O T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k G B L,k G K T,k B D B,k E B T,k D J T,k B G M,k D I O,k G B S,k A A L,k B F T,k D F A,k B F D,k E B B,k B D I,k E A E,k E B O,k B E S,k E D O,k F F K,k F S K,k G B M,k G L B,k B O D,k B T B,k D O I,k G A O,k D L A,k F D J,k D A G,k F S Q,k G L D,k D K I,k E E I,k F L L,k B S F]),
  ([N F G K,N G J L,P A B D,P K M R,P R S T,P L O T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G K T,k G L E,k B D B,k E B T,k D K E,k D I O,k A A L,k A S D,k B Q S,k B T E,k D B R,k D F A,k D G S,k G E O,k G E Q,k B D I,k B E T,k E A D,k D O R,k D S K,k E A E,k A S B,k A F A,k D K G,k D I E,k D F T,k E D O,k B E S,k E T L,k A T R,k F E J,k A R Q,k D F G,k D F J,k D F R,k A R O,k E D K,k G L A,k D E K,k A I E,k F K A,k G G A]), ([P D G K,P F I T,P R S T,N D F G,P L O T,N G K M,P A B D,P D E F,P G J O,P D K O],[k A A J,k A A M,k A K D,k A J Q,k A A L,k A J R,k E B O,k F D J,k D L A,k A D I,k G F I]),
  ([P G J O,N A F G,P A B D,N G K M,N B E M,N G J L,P D E F,N D F G,P R S T,P L O T,P D K O,P F G O,P F G J],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k B A M,k A R T,k E B T,k B B B,k D J F,k D J T,k A A L,k G D A,k D F A,k D J D,k B L R,k D O R,k E A E,k E B O,k B E S,k D R R,k G A Q,k E J O,k F E D,k G L G,k A E I,k B K R,k B O R,k B K A,k D M M,k A D Q,k D L S,k D A G,k F A S,k A D G,k E O Q,k F S Q,k G F D,k F L A,k D L O,k B S I,k F L T,k E E I,k B M T]), ([P D F J,N B D E,P D E F,P R S T,P L O T,N G K M,N D F G,P A B D],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k E B T,k D K E,k A T T,k A A L,k G E O,k G E Q,k D O R,k D J L,k D I I,k D I K,k B D D,k E L A,k E D O,k E G B,k B F G,k B O E,k G F I,k F T D,k A I R,k A I S]),
  ([N B D E,P D E F,P R S T,N D F G,P L O T,N G K M,P A B D,P J L O,P D G K],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k G L J,k B D B,k E B T,k D K E,k A A L,k B D I,k D J D,k E B O,k B D G,k E D O,k F A M,k A S K,k B F G,k D S A,k G A R,k F A K,k D L A,k A E B,k G F I,k B Q E]), ([N G J L,P A B D,P L O T,P R S T,N B E M,P D K O,P K M R],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k G K T,k G L E,k G L F,k B D B,k E B T,k B A A,k D K E,k D I O,k A A L,k A R M,k D G S,k D J D,k D I J,k G E Q,k B D I,k D O O,k D O R,k E A E,k E B O,k E D O,k A D E,k A K K,k A S K,k B F G,k E J A,k F B E,k F B J,k D D L,k A S E,k G L I,k D A J,k E G D,k B O R,k G L K,k A D K,k D K I,k B Q M,k F K T]),
  ([N D F G,P D E F,P R S T,P A B D,P D L O,P G M R,P L O T,P G J L],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k E B T,k D K E,k B T B,k A A L,k D G S,k B G I,k E B I,k B D K,k D O R,k E A E,k E B O,k A L E,k G E E,k B D L,k A K J,k E J M,k B A K,k D A E,k D D T,k A S K,k F B E,k B Q A,k B A J,k F B F,k F A J,k F K S,k D K I,k B M L,k G F I,k F Q I,k D L A,k E J K,k G A S,k G B A,k D I L,k F J I]), ([P D E F,P G J L,P L O T,P R S T,P A B D,P D L O,P G M R],[k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G L M,k D K E,k A A L,k B F T,k A F A,k B G I,k E A E,k A K J,k F B F,k F B I,k D D T,k D B O,k F F Q,k G E E,k D K G,k G G E]),
  ([P J K M,N D E F,P R S T,P L O T,P G J L],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k E B T,k D K E,k A A L,k E A T,k E B L,k D G S,k B G I,k E B R,k B R M,k G E E,k G J G,k D T S,k G D E,k G J I,k B O Q,k B I D,k B M M,k D L D,k A F S]), ([P D L R,P L O T,P R S T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k G I G,k G K D,k E B T,k D K E,k A L O,k A A L,k G E O,k B G I,k A L J,k D L L,k B D K,k E B D,k D F E,k D J L,k E T A,k B D L,k E S S,k E S T,k B R G,k A Q B,k B R E,k G L L,k G L O,k G L Q,k D A E,k D F G,k E T S,k F A B,k F L E,k B M D,k B R K,k D K M,k F T J,k F R Q]),
  ([P G J L,P B D E,P L O T,N D E F,P R S T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G L Q,k G L R,k E B T,k D K E,k A A L,k B M A,k D A E,k D F G,k A L M,k G E O,k B G I,k B D K,k B D Q,k D S K,k E B D,k E T S,k A K O,k D J L,k B D L,k B D O,k A K M,k A E T,k A Q B,k E I I,k F A B,k F L E,k D O F,k B R K,k G J T,k F T J,k D K M,k F R Q]), ([P A B D,N G J L,N D E F,P R S T,P L O T],[k A A A,k A A B,k A A F,k A A G,k A A K,k A A O,k G F A,k G K T,k G L R,k E B T,k D K E,k B R G,k D B K,k B G I,k B F Q,k F I D,k D K B,k D L L,k A L R,k E T A])
]
private def rsF6 : List (List Lit × List Cid) := [
  ([N F G J,P B D E,N D E F,P L O T,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G G O,k G L R,k G L S,k B D B,k E B T,k D J T,k B T B,k D F I,k A A L,k B F T,k D B L,k D F K,k D F L,k D F M,k D F O,k G L T,k D B I,k D G S,k B D E,k B D Q,k D O R,k D S K,k E A E,k E B D,k E B R,k B F A,k E D M,k B E S,k E D O,k B D O,k E L B,k F O D,k B K T,k B F F,k D F R,k A B L,k G G K,k G J R,k F S D,k G J A,k D O F,k A B J,k E E M]), ([P D F G,N D J L,P L Q R,P B D E,P F M Q,P F K L,P E G K,N A B D,P R S T,N K R S,P F G J,P G K L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F B M,k B D B,k D B E,k A A L,k B F T,k A M I,k D G A,k B D I,k B D Q,k D O R,k D S K,k E B D,k E D O,k B D O,k A D A,k A E Q,k A O S,k F M O,k F Q T,k E G F,k E L Q,k E T I,k E R D,k B K O,k B I Q,k D Q J,k F A F,k F G R,k F R K]),
  ([P J K M,P B D E,N D E F,P R S T,P L O T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k G I B,k G L Q,k G M A,k E B T,k D J T,k D K E,k A A L,k B F T,k D S G,k E D F,k G E F,k D B L,k F I L,k D I O,k G L T,k D B I,k D G S,k D J D,k E B D,k E B O,k G D J,k G D L,k D I E,k D J L,k B E T,k B J D,k F S I,k F S O,k E D O,k A Q B,k B E S,k D R E,k D I S,k B R R,k B F G,k B E I,k A M F,k E A K,k G K Q,k E D K,k E L O,k B S I,k G M B,k B I L,k B T E,k F L F,k B R K,k F T D,k A O A,k D Q R,k D R G,k A M T,k B T K,k F A M,k B J I,k F O D,k A K B,k D L Q,k A K A,k E O I,k B J E]), ([P B D G,N B E J,P D G J,P E F I,P F I T,N G K M,N E F J,N B I L,P G K L],[k E L J,k E Q B,k D L O,k B K R,k E E R]),
  ([N D F G,N A B D,N D E F,P R S T,N G K M,P J L O,P L O T,N J K M],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B I L,k B I D,k B T E,k B E T,k G K D,k B D B,k B D R,k E B T,k D K E,k D A E,k A A L,k G I A,k B E S,k B D I,k E B M,k D J D,k G E O,k B G I,k D S K,k E B D,k D B L,k B D G,k E D O,k B R M,k D J L,k A E T,k A Q B,k B F G,k F L F,k B R K,k F T D,k F T J,k D Q R,k D Q S,k A F I,k B T J,k B T K,k A F M,k B S L,k F L G,k G A R,k A G T,k E Q G,k G M E,k B I S,k B I T,k E T T,k F A D,k F G F,k A G L,k F R G]), ([P B D E,N D E F,P L O T,P R S T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G I B,k G L R,k G L S,k G M A,k G M D,k B D B,k E B T,k D K E,k A A L,k D B L,k A L M,k D I O,k G L T,k B A K,k B D R,k D J D,k G E O,k B D K,k B D Q,k D S K,k A K O,k B D I,k B E T,k D S I,k E B A,k B A J,k D F E,k D I E,k B D O,k A K M,k E D O,k B E S,k G M F,k A R D,k B F G,k E L Q,k E T I,k F B J,k E R G,k B I Q,k D Q J,k B L Q,k A F Q,k E E Q,k F O T,k D R E,k D Q K,k F G R,k B S M,k F R K]),
  ([N D E F,P L O T,P R S T],[k A A J,k A A K,k A A M,k G M G,k A A L,k B I D,k B M D,k B D K,k E B D,k G L T,k B D L,k G L Q,k A Q B,k D F G,k F L E]), ([N J K M,N B D E,P R S T,P A B D,P L O T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G L R,k G M I,k E B T,k D K E,k A T T,k B A K,k B R B,k D A E,k D D T,k D F G,k A A L,k A L M,k D J D,k G E O,k B G I,k G E Q,k B A J,k B D K,k D O R,k E A E,k E B O,k A K O,k D J L,k B F Q,k D I I,k D I K,k B D L,k A K M,k D K B,k B D D,k E L A,k F F L,k A D E,k A S K,k E D O,k E G D,k E T L,k B F G,k B O R,k D B R,k F A K,k F B J,k G L K,k D B D,k D I M,k E I L,k E M Q,k F B F,k B Q E,k F K I,k B M L,k G F I,k A R A,k D L A,k E J K,k B O A,k G B A,k A F R,k A T S,k F O J]),
  ([P B E M,P A B D,N A I O,P E M Q,N D L Q,N B D M],[k A A F,k A A K,k E S S,k A D O,k D B L,k E J Q,k B G G,k F I B]), ([N K M R,P A B D,N A I O,N D L Q,N M R S],[k A A F,k A A K,k A A O,k B R G,k D B K,k D B L,k E T A,k B G G,k E J Q,k F I D]),
  ([N B D E,P A B D,P R S T,P L O T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k G L R,k G M I,k G M J,k E B T,k D K E,k A A L,k B F T,k A L M,k E D F,k D B I,k B G I,k G E Q,k D O R,k E A E,k G D L,k A M A,k D B M,k D F E,k B F Q,k G E E,k F F Q,k A D E,k A L T,k D K B,k G G E,k E I M,k E J R,k A L R,k B Q G,k G M K,k G M L,k G L L]), ([P A B D,P L O T,P R S T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M I,k G M M,k E B T,k D K E,k A A L,k B F T,k A A Q,k D K G,k D K I,k D B I,k D F A,k G E O,k B G I,k G E Q,k B D K,k D O R,k E B O,k D B O,k D K Q,k D F E,k D I K,k B D L,k F L T,k A R D,k E L A,k F L Q,k A D E,k B S T,k E K B,k E G A,k E I M,k B S L,k B Q G,k G E E,k G L L,k E B I]),
  ([P G J L,P B D E,P R S T,P L O T],[k A A A,k A A B,k A A D,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G L R,k G L S,k G M O,k B A G,k E B T,k D J T,k D K E,k A T T,k A A L,k A D I,k D F A,k G E O,k B G I,k G E Q,k B D K,k B D Q,k D S K,k E A E,k E B O,k E B R,k D J L,k B F Q,k D I I,k D I K,k B D L,k B D O,k G B F,k D K B,k B D D,k E S Q,k F F L,k A E T,k A S K,k A L R,k E D O,k E L M,k E O R,k E O S,k B F G,k D D E,k D D O,k G I Q,k D Q S,k A J L,k E Q A,k F A J,k G I J,k A J J,k D T R,k B I T,k D Q O,k F K T,k D A D,k F G F,k G J F,k D Q B,k A T O,k G A T]), ([P E F I,P B D E,P L O T,P R S T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k G L R,k G M G,k G M O,k G M Q,k B D B,k E B T,k D K E,k A A L,k D Q A,k D Q B,k E L D,k D I O,k D G S,k B G I,k B D Q,k D S I,k G A R,k B F Q,k B D O,k E L M,k A S Q,k D K B,k D S B,k D D D,k A L R,k G I S]),
  ([P B D E,P L O T,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G L R,k G M G,k G M O,k G M Q,k G M R,k B D B,k E B T,k D K E,k A A L,k B F T,k B A A,k D I O,k D B I,k D F A,k D J D,k G E O,k B G I,k B D Q,k D S K,k E B O,k D I J,k B D I,k D F E,k B F Q,k B D O,k F L T,k A E T,k A S K,k E D O,k A R D,k D K B,k E O S,k F K T,k B F G,k E R G,k A L R,k G I J,k A G R,k D A F,k B J E,k E O J,k E O M,k D R T,k D S B,k G I S]), ([P L O T,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k G L R,k G M I,k G M O,k G M S,k B D B,k E B T,k D K E,k A T T,k A A L,k B F T,k A L M,k A A R,k B I E,k B I F,k B I I,k B I J,k D J D,k G E O,k B G I,k G E Q,k B D K,k B D Q,k D S K,k E A E,k E B O,k E B R,k A K O,k A M A,k F K O,k D F E,k D J L,k D J R,k B F Q,k D I I,k B D L,k B D O,k A K M,k A R B,k F I M,k F I O,k D K B,k B D D,k A E T,k F B G,k F D I,k F D O,k B J M,k D E R,k A L R,k E D O,k D T M,k D T R,k B F G,k G J F,k E D M,k B E M,k B F B,k F G Q,k G J E,k E S F,k D D T,k D E B,k F F Q,k G E E,k G G E])
]
private def rsF7 : List (List Lit × List Cid) := [
  ([P J K M,N J L Q,N B I O,P D E M,N A B D,N D I O],[k A A A,k A A F,k A A G,k A A K,k A A O,k D J Q,k B F T,k E D F,k B G G,k F F Q,k D F E,k G E E,k B J D,k F G Q,k E R T]), ([N J L Q,N E G K,N B I O,N A B D,N F I O,P D E M,P D E F,P B E G,N D I O],[k A A A,k A A B,k A A E,k A A F,k A A K,k A A M,k A A O,k B J B,k G O A,k D E I,k D J Q,k A A L,k D R A,k B A K,k D D T,k D F G,k B G G,k B D K,k B A J,k E T L,k B D L,k B L J,k D B R,k A E T,k E E O,k F S J,k E Q F,k G E O,k D I M,k D F E,k E R T,k F G Q]),
  ([N J K M,N E G K,P R S T,P J L Q,N A B E,P D E F,P D E G],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k G M T,k B J L,k B D B,k B D R,k D E I,k D K E,k B I B,k B A K,k D D T,k D F G,k A A L,k B G I,k B A J,k B D Q,k D O R,k D S K,k E A E,k E B O,k G E A,k B E Q,k B L J,k B D O,k E S F,k B D F,k F F M,k F S L,k E D O,k E T L,k E F S,k B F G,k A B M,k D B R,k D O K,k G B I,k F S J,k D K B,k G E R,k G A L,k D E K,k D D E,k F T S,k E K O]), ([N G J O,P G K R,N B I O,N A B D,P D E K,N J O R,N D I L,P G K L,N F I O,P J L Q,N F I R,N D I J,P D E F],[k A A F,k A A G,k A A K,k A A O,k D F R,k D K E,k E T L,k B F G,k B G I,k G B I,k G B J,k D K B,k D B R,k G A L,k F B J,k F S J,k F T S,k B I L,k D E T,k E R J,k F A L]),
  ([N K L O,P G J O,N B I O,N D I O,N A B D,N J O Q,N D I R,P D E K,P J L Q,N G I R,N F I R,P D E F,N K O Q],[k A A A,k A A B,k A A F,k A A K,k A A M,k B E O,k B F M,k B D B,k D F A,k D G S,k D K B,k G D M,k F K M,k G A L,k G B T,k A E T,k F B L,k F A L,k F A S,k E O S,k G J A,k E R O,k B I E,k B L G,k F E I,k E D R,k A M E,k D B O,k D D I,k F E Q,k E R J,k B I L]), ([P F G J,P L M S,N D G J,P G J Q,N F I R,N F I O,P J L O],[k A A F,k G A J,k F S G,k G E K,k D A G]),
  ([N E G K,P D E M,P R S T,N A B D,P D E F,P D E K,N A B E,P D E G],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k G M T,k B J L,k B D B,k D E I,k D K E,k B I B,k A A L,k B F T,k B D A,k B G I,k B D M,k B D Q,k D O R,k D S K,k E A E,k E B O,k E B R,k G E A,k B D O,k B J B,k F E O,k G O B,k A K K,k B D F,k B D J,k D R A,k D R D,k B J Q,k D F D,k B E Q,k G O D,k E D O,k E D Q,k A K S,k B E J,k E D F,k B F G,k B G A,k E D K,k D F E,k D E K,k A R D,k F D I,k F D O,k D T M,k D T R,k G O E,k B A O,k G O F,k E S G,k F F J,k B L M,k D E S,k B I S,k E R O,k E R R,k E T Q,k F G J,k F G O,k A B O,k D D K,k G O G,k F S B,k D B O,k D M R,k E K M,k F I E,k G D G,k D G F,k F T M,k B B L,k D F B,k G D F]), ([P G L Q,N A B D,N B I O,P D F J,N D I Q,P F G L,N J O Q],[k F I I,k F T B,k B I L,k E R J]),
  ([N M Q R,P E F K,N A B D,N E F G,N B I O,P K L O,N D I Q,P D F G,P D E M,N K L Q],[k A A F,k D F E,k D J L,k F I A,k F I J,k E S A,k B L B,k E G I]), ([N B D F,N E F G,N J O R,N G J O,N A B D,N B I O,P K L O,N D I Q,P D E M,N K L Q,N D I O],[k A A A,k A A B,k A A E,k A A O,k B I L,k B I O,k F F O,k F F E,k D D K,k G O K,k E D F,k G B O,k F B T,k D B T]),
  ([P M Q R,N F J O,N J O R,N M R S,N E F G,P D E G,N D J K,N G J O],[k A A A,k A A O,k G B O,k E D F,k D B T,k F B S,k F T T,k D E M]), ([N A B D,N B D E,P R S T,P D E F],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k B I E,k B I G,k B I I,k G F A,k G M T,k B D B,k D K E,k B I B,k A A L,k B F T,k G O I,k B D A,k B G I,k B D M,k B D Q,k D S K,k E A E,k E B O,k G E A,k A O I,k D T A,k B D O,k B J B,k A E T,k A K K,k B D F,k F E I,k B B B,k D R D,k E Q D,k F B G,k E D O,k A K S,k D F S,k D J B,k B F G,k F I G,k E T R,k F F O,k F S M,k D J I,k D B S,k E T O,k G O J,k D J K,k E D A,k G O L,k E R J,k G A B,k G O M,k D F E,k F G E,k F I A,k A E E,k E S A]),
  ([P K L O,P D G K,P R S T,P A B D,P B D F,N B D E,P G M Q],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k D O L,k E A S,k G D I,k B B O,k D K E,k A A L,k E G B,k B M M,k E D O,k D O R,k E A E,k E B D,k E B O,k B F G,k E J K,k F F J,k F O A,k F S M,k D E I,k B M Q,k E T O,k B M L,k F L O,k F Q B,k A F G,k A G Q,k D L A,k A F R,k G B A,k F O J,k A T S]), ([P D G K,P B D F,N B D E,P D E F,P R S T,P G M Q],[k A A F,k A A G,k A A J,k A A K,k A A M,k G M T,k G O O,k D K E,k B I B,k A A L,k G O Q,k D O R,k E B O,k G E A,k D J D,k G E R,k E J K,k A D E,k A S K,k E I K,k F A K,k D L A,k G B A,k A T S,k F J F,k F J G,k A O E,k D E K,k B O B,k F B A,k A F R,k B M L,k F O J]),
  ([N D E G,N D G K,N E I O,N B D E],[k A A G,k A A O,k A D M,k B M K,k B F T,k B O R,k F M T]), ([N G K M,P F G J,N F I O,P E K L,N B D E,N A I J,P A B D,N E G M,N D G K],[k A A F,k A A G,k A A K,k A A M,k A A O,k A O M,k B O R,k D K E,k B M T,k E G D,k B G I,k D A E,k F A S,k G E E,k F S G])
]
private def rsF8 : List (List Lit × List Cid) := [
  ([P F G J,P E K L,N B D E,N D F J,P R S T,P L Q R,P A B D,N E G M,N D G K],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A I B,k G M T,k B M L,k B D B,k E D A,k D J T,k D K E,k B I B,k B G G,k A J O,k A A L,k B F T,k A F D,k B F O,k B D Q,k D O R,k E A E,k E B O,k G E A,k D B A,k B D O,k B D F,k B E D,k E L A,k E D O,k F S I,k G O T,k B F G,k B A J,k F S K,k G B J,k G E E,k B L A,k F E I,k F S G,k D E B,k D E E,k F S Q,k B F A,k F A L,k B M T,k F L T,k F O L,k D M T,k G A J]), ([N K L O,P B D F,N E F M,P A B D,N B D E,P R S T,N E G M,N D G K],[k A A A,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k D K E,k D F A,k A J O,k A A L,k B F T,k B G I,k G E Q,k D O R,k E B R,k B F Q,k D B A,k D K B,k E L A,k E G B,k G Q A,k B T B,k D F G,k D K S,k G E E,k F S D,k F S A,k A O D,k F A L,k B M T]),
  ([P B D F,N E F M,P R S T,N B D E,P D E F,P G M Q],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k G M T,k G O O,k G O R,k B D B,k B B O,k D K E,k B I B,k A A L,k A J O,k D A L,k B D A,k D O R,k E B D,k E B O,k E B R,k G E A,k E J K,k G O S,k A D E,k B D F,k B D J,k F D T,k A B T,k A D B,k E D O,k E D Q,k G Q B,k E G B,k E I B,k B F G,k D B B,k F S J,k B T R,k B D T,k F S B,k D K S,k B T B,k B T E,k F S G,k G B J,k E K T,k F D S,k E G T,k D E E,k B Q F,k E D M,k F D K,k D L A,k G B A,k A T S,k F J J,k F G I,k D F B,k D K B,k G Q A]), ([P G K M,P F G J,N D I O,N B D F,N F I O,N J O Q],[k A A G,k A A O,k B F T,k G B J,k F S K,k F E Q,k B O D]),
  ([P F G J,N D G K,N B I L,N B D F,N D I O,N F I O,N J O Q,P D E F],[k A A D,k A A E,k G Q E,k D I G,k D A L,k B O R,k A K G,k A D Q,k E T L,k E Q I,k D B R]), ([P F K M,P E F G,P D E F,P R S T],[k A A F,k A A G,k A A J,k A A M,k A A O,k D K E,k A A L,k B F T,k E A E,k E B R,k F E B,k F S D,k F S S,k D S L,k B B S,k G D G]),
  ([P G O R,P D F K,P A B D,P D E F,P G J O,P R S T],[k A A E,k A A J,k A A M,k G M O,k B I B,k D T T,k G D G,k A A L,k G D B,k A J S,k E B R,k B O Q,k E T Q,k B A B,k D L D,k D D K,k F A R]), ([N F K L,N A D G,N D G K,N E F M,N D I O,P D E K,N B D J],[k A A E,k A A K,k A A M,k D D K,k D G S,k A J O,k F E M,k E L T,k B Q Q,k B J K,k E G Q]),
  ([N B D G,P E F G,P D E F,N D I O,N F K M,P F M O,P D F K,N D G K,P D E K,N A I O,P A B D,P G J O,P J L O,N G O Q],[k A A F,k A A K,k A A M,k F E G,k B O T,k D J M,k B O Q,k A J R,k B G I,k E K K,k F F G,k E J M,k G Q J,k F F E,k G F R,k D E T]), ([N D G K,P F M O,P D E F,P R S T,N B D E,N B D F],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M T,k G O O,k B D B,k D K E,k B I B,k A A L,k B G I,k D O R,k D S K,k E A E,k E B O,k G E A,k F E G,k A E T,k B D F,k E D O,k B F G,k G Q F,k D B O,k D F G,k D F J,k D F Q,k G Q G,k G E E,k E D K,k A O D,k B O K,k B M T,k G Q I,k B B S,k G Q K,k D L E,k E J L,k E T Q,k F J M,k D D M]),
  ([P E F G,P E K L,P D G J,P F K L,P D E F,N D I O,N A D G,N F K M,P F M O,N B D J],[k A A F,k A A G,k A A K,k A A M,k A A O,k G F R,k D K E,k D S M,k F F G,k B G I,k D F G,k G E E]), ([P G J L,N E F L,P G M Q,P D F L,P L Q R,N B D E,P R S T,P F G J],[k A A J,k A A K,k A A M,k A A O,k B M G,k G M T,k B I B,k B G G,k D D Q,k A A L,k B D Q,k D O R,k E A E,k E B O,k G E A,k B D O,k E K J,k F S G,k A K K,k A B G,k G E E,k B M A,k D D T,k E I G,k F B F,k D M Q,k B K F,k F K K,k F O G]),
  ([N J K M,P D F L,P L Q R,N E F L,P G M Q,P R S T,N B D E,P G K L,N G K M,N A D F,N B D F,N E F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k G M T,k B M G,k D D B,k E D A,k B I B,k B G G,k B R B,k D D T,k A A L,k A B G,k G O O,k B F O,k B D Q,k E A E,k G E A,k D I K,k B D O,k A K K,k F F A,k E F G,k E F I,k B K A,k B L J,k E O B,k F B G,k D L J,k B K F,k F K K,k F O G]), ([N F K M,P F K L,P R S T,N B D E,P D E F,P G M Q,P F M O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A T J,k G M T,k G O O,k B D B,k D I A,k D J T,k D K E,k B I B,k A A L,k B D A,k B G I,k D O R,k E A E,k G E A,k F E G,k A D E,k A K K,k B D F,k B D J,k A O D,k G Q D,k F B E,k E D O,k E D Q,k B O K,k B O L,k G Q L,k B L G,k B F G,k B G A,k E I O,k F F E,k A J Q,k F F K,k B F M,k D E T,k D J B,k G E R,k D K B,k E I R,k D D M,k F J S,k E J M,k G Q M,k D B O,k D B R,k F B J,k B K K,k F T D,k F T J,k E K O,k E K R,k G Q O,k G Q Q,k D I M,k A S T,k B K M,k F F B,k D D E,k F L A,k F F R,k B Q M,k E O D,k E E B,k B J Q]),
  ([N E G K,N B E K,N D F G,N A D F,N G K M],[k A O O,k B Q M,k A O M,k E E B,k B J Q]), ([P E K L,P D F J,P R S T,N E F J,P B E F,N B D E,N F O R,N F J L,N D F G,N A D F,N G K M,N B D J],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B M E,k B L F,k D D E,k D D G,k B D B,k D J T,k D K E,k A A L,k A B G,k E D M,k B G I,k B D Q,k E A E,k B D O,k F F R,k E O D,k G Q S,k F L A,k D J A,k D J B,k D J E,k G E K,k F E M,k F Q K,k B K G,k E J F,k F O F,k D M Q,k F K J])
]
private def rsF9 : List (List Lit × List Cid) := [
  ([P J K M,N E F J,P R S T,P G M Q,P D G K,N D F K,N B D E,P A B D,P F J O,N B D F],[k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k A I E,k D K E,k A A L,k B F T,k B G I,k B D Q,k D O R,k E A E,k E B D,k E B O,k G E E,k B D O,k F F K,k F O B,k F S O,k G F E,k B O J,k A I S,k E K I,k F F B,k A I R,k D T Q,k D D E,k E J M,k A T S,k G Q T,k B Q Q,k D E S,k D E T,k E G O,k G E K,k F F J,k D E I,k E L S,k B J M,k F O E,k F O J,k F K J,k E Q K,k D L J]), ([N A D F,N J K M,N G K M,N B D F,N E F L,P G M Q,P R S T,N B D E,N E F J],[k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k G M T,k D D B,k D K E,k B I B,k B R B,k A A L,k B G I,k E A E,k E B O,k G E A,k F S M,k A K K,k B F Q,k D J B,k F B K,k D K B,k E F G,k G Q Q,k B K A,k E M T]),
  ([P F K M,N B D F,P R S T,P D E F,P J M Q,N B D E,P G M Q,P D G K],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k G M T,k G O O,k B D B,k B F E,k D K E,k B I B,k A A L,k B F T,k B G I,k B D M,k B D Q,k D O R,k E A E,k E B O,k G E A,k F T K,k B D O,k F F F,k F F K,k B O I,k B D F,k F E F,k D J G,k D T M,k E D O,k A S O,k G A A,k F E D,k G R A,k A T A,k B D R,k B R B,k D D B,k D D T,k G R B,k F F D,k A T F,k F S M,k F T L,k E K J,k E L F,k D J B,k G E R,k D K B,k E M S,k B Q M,k E M T,k G A L,k D I M,k F B A,k B K A,k B R D,k B M L,k F O Q,k F E L,k E F F,k G F B,k E K F,k G B A,k F Q J]), ([N M Q R,N B D E,P D E F,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M T,k G O O,k B D B,k D I E,k D J L,k D J R,k D K E,k B I B,k A A L,k B F T,k B D A,k A T R,k B G I,k D O R,k E A E,k G E A,k F E G,k A K K,k B D F,k B D J,k G Q D,k A K I,k E D O,k E D Q,k G Q L,k B G A,k F F K,k G R D,k B B B,k G Q R,k D D K,k D G R,k F E E,k F F J,k F F O,k F T G,k D F S,k B O E,k E T R,k B Q I,k D B S,k E L T,k F E S,k E J M,k G D D,k F J R,k D D A]),
  ([N B D E,P D E F,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k G F A,k G O O,k G R E,k A A L,k E D F,k G E O,k D O R,k E A E,k E B O,k D O L,k G D I,k F F O,k F S M,k E D O,k B Q A,k F B R,k B T J,k D D B,k E J M,k D D R,k E G B,k F E D,k F J T,k G A E,k B O M]), ([P A B D,P K L O,N F I O,P D E F,P B D E,N A I K],[k A A E,k D K I,k E I A,k F L S,k B S S]),
  ([P E K L,P D G K,P K M R,P R S T,P D E F,P K L O],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k G R F,k A Q S,k D S E,k G D K,k B F J,k D K E,k A A L,k E L M,k A Q T,k D O R,k D S K,k E B O,k F M A,k A D D,k E R A,k E R G,k E S G,k F L S,k F S M,k G R G,k D Q B,k B L E,k D D B,k G B A,k E D F,k A T S,k F Q L,k D J L,k B J Q,k F O J,k A B A,k A G G,k E K D,k B I T,k E M I]), ([N G K M,P K L O,P D E F,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k G F A,k G R F,k B E A,k D S E,k G D I,k G D K,k D K E,k A A L,k D J G,k E L M,k E D O,k E D G,k D O R,k D S K,k E B O,k E B R,k D D J,k A E R,k F S M,k E M M,k D D B,k D D K,k E D F,k E S K,k F S B,k D J L,k D O S,k D B R,k F S J,k D A L,k D E I,k G R I,k E M L,k B S S,k E M G,k E R E,k E K D,k F Q F,k E G K,k B K F]),
  ([P K L O,P D E F,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k G R F,k G R J,k B D B,k B E A,k D S E,k G D I,k G D K,k B F K,k D K E,k A A L,k G I F,k B B D,k B D T,k E L M,k E D O,k B D Q,k D O R,k D S K,k E A E,k E B O,k E B R,k B F G,k D D J,k B D O,k A D D,k A E R,k E R A,k F F J,k F S J,k F S M,k G B J,k G R G,k E M M,k B L E,k B I S,k D D K,k E R O,k F S B,k D O S,k D B O,k E S I,k F S G,k B J R,k E M F,k D A G,k D A I,k E K D,k B S S,k F S Q,k E D M,k F L S,k E O K,k D M T,k D Q B,k B T A,k G B A,k G E K,k F Q K,k G I R,k D B J]), ([P F G J,N F G K,P R S T,P D K L,P F J O,N A B D,N D G J,P L Q R],[k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A R J,k A I A,k D J T,k E B Q,k B G G,k D A E,k A A L,k B F T,k B K L,k D A K,k G E E,k B D Q,k D O R,k D S K,k E B O,k B D O,k E S I,k F S G,k B J R,k D A G,k D A I,k E K D,k F S Q,k B F A,k E O L,k G I R,k B J E,k D M I,k F D L]),
  ([P E F G,P G J O,P D E F,N A B D,P J L O,P R S T],[k A A A,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k D S O,k G F A,k G M T,k G O O,k G Q G,k G R K,k D J T,k B I B,k A A L,k B F T,k D F G,k D O S,k D O T,k D I B,k D B I,k D F A,k G E O,k D O R,k D S K,k E B R,k G E A,k D S F,k G A M,k D F E,k E R A,k F S A,k A E T,k E L M,k A R D,k F Q L,k E O S,k D D E,k E R G,k B K G,k G B F,k A G R,k E E E,k B J E,k E K E,k E O O]), ([N D G K,N A B D,P R S T,P D E F],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B I S,k G M T,k G O O,k G R K,k B D B,k D A L,k D J T,k D K E,k B I B,k A J O,k A A L,k B F T,k D B I,k D F A,k G E O,k G E R,k B G I,k G E Q,k D O R,k D S K,k E B O,k G E A,k D J L,k D A R,k B F Q,k D B A,k A E T,k B D F,k B B O,k G I I,k D K B,k E S Q,k E O S,k E D O,k E R S,k E L M,k B F G,k D D J,k G I J,k D A E,k D A J,k G E E,k G R M,k D B O,k E S I,k F S G,k G R L,k D A G,k F S K,k F S Q,k A K A,k A O O,k B S I,k B J E,k A O M,k E O L,k B K G,k E K D,k E D T]),
  ([N A B D,P D E F,P R S T],[k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M T,k G O O,k G R K,k G R O,k D K E,k B I B,k A A L,k D F A,k D J D,k G E O,k D S K,k E B O,k G E A,k D F E,k D J L,k E R A,k A E T,k A S K,k A R D,k E O S,k E Q B,k E R G,k A G F,k B I T,k F K T,k A G G,k D Q B,k F O J,k G B A,k A T S]), ([P D G J,N E F I,N F I O,N J O Q,N D G K,N D E J,N A I J,P A B D],[k A A O,k A G B,k E G D,k F L L,k B O R,k G B J]),
  ([P D E F,P R S T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k G M T,k G R F,k G R K,k G R Q,k B D B,k D K E,k B I B,k A A L,k D F A,k D J D,k D K G,k D K I,k G E Q,k D O R,k E B O,k G E A,k D K Q,k D B O,k D I K,k A S K,k B D F,k E L A,k F K T,k E D O,k E G A,k A G F,k B F G,k G R R,k D A J,k E K T,k F L L,k E E I,k B S F]), ([N E G I,P E K L,N D E F,P E F I,N G I O],[k A A K,k F M D,k G J G,k D G S])
]
private def rsF10 : List (List Lit × List Cid) := [
  ([P E F G,N D F K,N A E G,P A B D,N G K M,N E I O,P G M O,P G K L],[k A A K,k A A M,k F M K,k A A L,k A S B,k B D K,k B O K,k B D L,k E E G,k A Q B,k B T E,k F L F]), ([N G K M,N D E G,N D G K,P R S T,P A B D],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B S I,k A K B,k B O R,k D A M,k G M T,k G R S,k B D B,k D A L,k D K E,k B I B,k B S F,k A A L,k D A S,k B G I,k D O R,k E B D,k E B O,k G E A,k F M S,k A D E,k B D F,k D G R,k G E R,k A B T,k E I S,k E D O,k D A R,k E G D,k F Q T,k D A E,k D A K,k F S O,k G E E,k B R R,k F M Q,k A M S,k F A T,k G S A,k A M L,k E E D,k A R T,k E K O]),
  ([N K L O,P E G J,P R S T,P D F J,N F G J,N B D F,P J L R,N D E J,N E J L],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B M R,k B S O,k B D B,k D K E,k D G S,k A A L,k B D I,k B G I,k F A F,k E B D,k E D O,k B F Q,k B I O,k B O K,k B F G,k D K B,k F S R,k F T E,k B F A,k F D A,k F R I,k D K L]), ([P B D E,N D G K,P A B D,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M O,k G R S,k B D B,k D J T,k D K E,k B I B,k A J O,k A A L,k B F T,k B D A,k B G I,k D O R,k E B D,k E B O,k E B R,k G E A,k E J J,k B R Q,k A D E,k B D F,k B D J,k A B T,k A D B,k E D O,k E D Q,k E G A,k E I A,k B F G,k D B B,k B S S,k B E D,k G R T,k D K K,k B S F,k G S B,k F M R,k F M T,k F S K,k G B J,k G K Q,k B A J,k A R L,k E K S,k B T B,k G E E,k E G S,k E E G,k F M Q,k B Q F,k B O J,k D F K,k D F M,k F O D,k E D M,k G S D,k F D F,k D K L,k D K M,k F R S,k A R E,k F J A,k F F T,k D G T,k D G M,k F A F,k F R I,k B O K,k F S R]),
  ([P D I R,P E J O,N E J K,P B E G,P E G I,P R S T],[k A A J,k A A M,k A A L,k B D Q,k E A E,k B D O,k D M Q,k D R D,k E E J,k E Q L,k B J O]), ([P D G J,N F G J,P L M S,P G J Q,N D I R,N D I O,P J L O],[k A A F,k F K L,k F F G,k G E K,k D F K]),
  ([N F G J,P L M S,P R S T,P A B D,P E F M,P J L O,N E J K,P D E J,P D E G],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A M,k A A O,k B D B,k D K E,k D F G,k A A L,k B D I,k E D F,k D O R,k E A E,k E B R,k E D O,k D I E,k B F G,k D F R,k A T R,k F O T,k F E I,k F M B,k A G Q,k F D M,k B Q L,k F O K,k G S F,k G S G,k B O Q,k D L D,k E J L,k G D G,k A G J,k B B S,k F O M]), ([P F G J,N D G K,P A B D,N A I J,P D F J,N E I O,N D E F,N F I O,N J O Q],[k A I A,k G K Q,k E G D,k B O R]),
  ([N D G K,P A B D,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M O,k G R S,k G S E,k B D B,k D A L,k D J T,k D K E,k B I B,k A J O,k A A L,k B F T,k A D J,k B M F,k B M I,k B G I,k D O R,k E A E,k E B D,k E B O,k E B R,k G E A,k F M O,k G O S,k A D E,k A K K,k B D F,k B O K,k A B T,k F B G,k E D O,k A I K,k A O G,k B F G,k B M Q,k G S J,k D F G,k D F Q,k G E E,k F E I,k F E L,k G S I,k D E O,k D G Q,k G B F,k F L D]), ([N F G J,P A B D,P R S T],[k A A A,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G R S,k G S K,k D J T,k D K E,k A R M,k B Q R,k D F G,k D F I,k D F J,k A A L,k B F T,k A J Q,k B G I,k A I F,k D F S,k B D E,k E D K,k D O R,k E A E,k E B D,k G E E,k E D O,k D G A,k F F F,k F F J,k F F G,k D F R,k F K A,k B R S,k D G R,k D F K,k E J M,k F L D,k F F R,k F O D,k A O L,k F E I,k E O E,k F A F,k A O K,k B J T,k E K G,k E E A]),
  ([P F K L,N D J L,N A I J,P F G J,N E I L,P E F G,N F K M,N B D J,N G K M,N D I O,P D F K],[k A A K,k E O E,k F F E,k B J T,k D J D,k E G E,k F L F,k B Q S]), ([N F K L,P E K O,N A I O,N D I O,N A D E,N A E F,N F G M,N B D J,N D J K,P D G K],[k A A E,k A A K,k B R A,k D G S,k F F J,k D F S,k E M A,k B J S,k A B B,k E G M,k E K A,k F E M,k B Q Q]),
  ([P J K M,N E J L,P R S T,P D F K,P A B D,P D E J],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G R S,k G S K,k G S L,k B D B,k F L I,k D J T,k D K E,k D E Q,k A A L,k B F T,k D O M,k E D F,k A O R,k A G K,k B D I,k B D S,k B D M,k B D Q,k D O R,k E A E,k E B D,k E G A,k D I E,k D J L,k E D O,k E D G,k B D O,k F F F,k F F K,k F F Q,k B M D,k B M F,k B M I,k B B O,k B F G,k D T D,k E G G,k F O O,k F Q E,k F M K,k F O T,k A Q G,k A G Q,k E K G,k A G O,k E J M,k G S O,k F Q G,k G S M,k D K B,k F F R,k F K M,k B L L,k D M Q,k E J G]), ([P D E J,N B D F,P R S T,P A B D,N D E G,P J L O],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k G R S,k B D B,k B D S,k D K E,k A A L,k B F T,k B D I,k B D M,k B D Q,k D O R,k E A E,k E B D,k E D O,k B D O,k A D A,k F E K,k F E L,k E G A,k B M D,k B M F,k B M L,k F M O,k B O K,k G S Q,k B D R,k B L K,k B Q O,k F L J,k D G E,k F R A,k A G Q,k E J G,k E Q L,k A G O,k D M Q,k D L I,k E J M,k B Q A,k B Q D,k F F O,k F I K,k G E O,k D K B,k B B Q,k F K M,k F O Q]),
  ([N J K M,N D E J,P A B D,P R S T,N F J L,N B D F,N F J M],[k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k B S L,k G M O,k G S K,k G S L,k A T A,k D K E,k B I B,k D G J,k B A K,k A A L,k A Q J,k B O K,k B G I,k B D S,k B A J,k B D Q,k D O R,k E A E,k E B D,k G E A,k E B E,k B D O,k F O A,k A D E,k A K K,k A Q B,k B F M,k D G R,k D J B,k G E O,k G E R,k D K B,k E I O,k F A A,k D J L,k D T D,k F R K,k F S T,k B K K,k F B J,k B Q S,k D G A,k E L E,k D K M,k E J J,k F R S,k F I R]), ([N F K M,P F K L,N F J L,P G M Q,P R S T,P B D E,P A B D,N D E J,N K R S,N B D F],[k A A A,k A A F,k A A G,k A A J,k A A K,k A A M,k A T J,k G S E,k B O K,k D I A,k B G D,k B G T,k D I L,k A A L,k A T E,k F A F,k B G B,k G D O,k D O R,k E A E,k E B D,k G S S,k A D E,k E J J,k F F E,k A Q B,k F O B,k E I O,k B F M,k F A A,k D K B,k D K L,k D K M,k F R K,k F R S,k F S T,k F I R,k B K K,k D G A,k E T M])
]
private def rsF11 : List (List Lit × List Cid) := [
  ([P F K M,N K R S,P R S T,P A B D,P B D E,P D F O,P D F J,N F J L],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k G S K,k B D B,k D K E,k D G J,k A A L,k B F T,k B D I,k D O R,k D S K,k E A E,k E B D,k E D O,k E J J,k E J K,k E S L,k F F K,k B F G,k A E D,k D J G,k F T E,k B Q F,k F T R,k A I R,k F D A,k E D M,k E J M,k D K M,k F R S,k F I R,k F I T,k F J A,k B R D,k D J E,k E O F]), ([P D F J,P J L O,P A B D,N D E G,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k G R S,k G S K,k B D B,k B D S,k D J T,k D K E,k A A L,k B F T,k B D I,k B E K,k B G I,k D O R,k E A E,k E B D,k E D O,k A D A,k F F A,k F F B,k F F D,k B F G,k E G B,k B R R,k D G L,k G S R,k B S Q,k G S S,k A M S,k B E I,k E D F,k F O B,k E A L,k E D K,k D J L,k B M Q,k B O O,k E J J,k G T A,k A T K,k G S T,k B O L,k D G R,k F D Q,k D F S,k E T M,k B O E,k F T D,k F T F,k F D A,k E D A,k D K M,k D I D,k F R S,k F G A,k A R E]),
  ([N F K L,P F K O,N B I O,N D F J],[k A A B,k A A E,k A S R,k B T R,k F A O,k A I K]), ([P E F K,P J L O,P A B D,P R S T,N D F J],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M O,k G R S,k G S K,k G S L,k B D B,k B D S,k D K E,k B I B,k A A L,k B F T,k A I B,k B D I,k B G I,k D O R,k D S K,k E A E,k E B D,k G E A,k E D O,k F F K,k A Q B,k B T Q,k B T E,k A T D,k E K Q,k G T D,k F M M,k D J B,k G E R,k F A D,k F A M,k F L F,k D I L,k F M L,k B M D,k A M M,k E F L,k D K M,k E J J,k F O B,k F R S,k B Q A,k F I S]),
  ([N E F J,P F L O,P R S T,P A B D,P B D E],[k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M T,k G R S,k G S K,k D K E,k B I B,k A A L,k B F T,k B R R,k B G I,k D O R,k E B D,k E B O,k G E A,k E J J,k F S M,k F S O,k A Q B,k D J B,k G E R,k E T T,k F A D,k D I L,k E K R,k D K M,k E F L,k F R S,k B Q A,k F I S]), ([P J L O,N D E G,P A B D,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G R S,k G S K,k G T B,k B D B,k D K E,k A A L,k A F I,k G T E,k B D I,k B G I,k D O R,k E B D,k B M F,k B R S,k E D O,k F T K,k B S R,k B T Q,k G T F,k A M O,k A M S,k E K O,k F M L,k B O J,k E A L,k E G R,k B T M,k F A M,k E J K,k B Q F,k E D M,k F J J,k D J E]),
  ([N J L O,P A B D,P R S T],[k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M O,k G R S,k G S K,k G S L,k D K E,k B I B,k D B E,k D I O,k A A L,k A J Q,k B G I,k B A F,k D O R,k E A E,k E B D,k G E A,k G E E,k F F J,k A D E,k A Q B,k G E R,k E I L,k F A B,k F L E,k D I L,k B Q A,k B M D,k D K M,k E J J,k F R S,k F I S]), ([N K L O,P A B D,P R S T],[k A A A,k A A B,k A A D,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M O,k G R S,k G S K,k G S L,k G T I,k B D B,k D K E,k B I B,k D J D,k A A L,k B F T,k G E O,k G E R,k A J Q,k B D S,k G T G,k B D I,k B G I,k D L F,k D O R,k E A E,k G E A,k D I E,k A F B,k A F F,k A F T,k E D O,k B F Q,k A D L,k F F K,k A K K,k A I E,k F K R,k F E K,k F E L,k B F G,k D K B,k B M I,k F B G,k G S Q,k F O O,k F O T,k B Q M,k D E K,k B D R,k G S F,k F K A,k F K M,k E J M,k B Q D]),
  ([P A B D,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k G F A,k G R S,k G S K,k G S L,k G T I,k G T J,k D K E,k A A L,k A J Q,k G T G,k D O L,k G D I,k D O R,k E A E,k A F B,k A F F,k A F T,k A G D,k E G D,k E D O,k F F O,k A I E,k F E Q,k E G A,k F E L,k F E M,k B F G,k G B Q,k B M I,k G S Q,k F L K,k B O T,k B Q A,k D G E,k A G I,k E J M,k A G O,k F K B,k F O T,k B O S,k D I E,k G B O]), ([P E F G,N D K L,N G L M,P F G J,P R S T,N G J O,N D E G,N E J K,N J K M],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k G F A,k G M T,k G R S,k G T K,k B S L,k F L J,k D K E,k D B I,k A A L,k B I D,k D G E,k D S E,k G D I,k D S K,k E B D,k E D O,k E R D,k B F G,k F Q R,k F R A,k F O R,k B S J,k D G F,k G B O,k F R B,k D I E,k F F S,k B I Q,k E L Q,k B T F,k B T I,k F M J,k G D D]),
  ([N J K M,N D E G,N G L M,P F G J,P R S T,P K L O,P E G J],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A M,k G F A,k G R S,k G T K,k G D I,k D K E,k A A L,k B I D,k E D O,k D S K,k E A E,k E B D,k E B O,k B F G,k E S R,k F F O,k F O A,k F S M,k A L D,k B S L,k B R R,k A L B,k E R D,k B J E,k F O S,k F Q A,k E S A,k A T I,k B A T,k B S D,k B S K,k A M T,k A O K,k G T L,k A F E,k B R K,k B I L,k F T D,k E Q J,k D J L,k D A B,k G A E,k F Q S,k B S B]), ([N E F G,P E F J,P R S T,P G M Q,P D G K,N E J K,P L M S,N F J L,N D E G],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k G R S,k G T K,k A F E,k B D B,k B B O,k D K E,k D G J,k A A L,k B K B,k B R K,k B I L,k B D I,k B D Q,k D O R,k D S K,k E B D,k E D O,k B D O,k B F G,k F T D,k A O A,k E R J,k E S B,k A M T,k B T K,k B J I,k G E K,k E J T,k E M E,k B I T,k F D D,k F G B,k D M E,k F R F]),
  ([P E J O,P D F K,N A I O,N E J K,N B I O,P K L O,N F G M,N A B D,P F G K,P B D E,P J K O],[k A A E,k A Q M,k E R D,k E R E,k E T M,k B S S,k B I L,k B K K,k E S G,k E M D,k E G J,k E J T]), ([P K L O,P D G K,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k G F A,k G R K,k G T K,k B E A,k D S E,k G D I,k G D K,k B F J,k D K E,k B I B,k A J Q,k A A L,k B I D,k B D T,k E D O,k B E D,k B I A,k D O R,k D S K,k E A E,k E B D,k E B O,k B F G,k E D J,k A E R,k F F I,k F F J,k F F K,k F O A,k F S M,k D I S,k D E I,k D F S,k D J A,k B B B,k B R R,k A O F,k E M O,k A R K,k F M L,k G T M,k B E I,k E D F,k E D K,k D F E,k D I E,k D J L,k A R D,k B B O,k G T O,k E R G,k A M G,k F M I,k F M K,k F M M,k B B G,k B T R,k B B I,k G T Q,k F O T,k F Q R,k A F Q,k B T I,k B I Q,k E L Q]),
  ([N E J K,P D J L,N B I O,N A B D,N D E J,N D E K],[k A A F,k A A G,k A A K,k A A O,k B S L,k A G M,k D K E,k B J D,k B G I,k E R T,k G E E]), ([P E F G,P F G J,N A B D,N B I O,P D J L,N G K M,N E I L,P G K L],[k A A K,k F L E,k F L F,k D I O,k B L Q,k E R T,k E E Q])
]
private def rsF12 : List (List Lit × List Cid) := [
  ([P D G K,P R S T],[k A A A,k A A B,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M T,k G R S,k G T K,k G T R,k B D B,k D K E,k B I B,k A A L,k B F T,k B I D,k D F A,k D J D,k G E O,k B G I,k B D Q,k D S K,k E A E,k E B D,k G E A,k E T T,k D F E,k D J L,k B F Q,k B D O,k F F K,k A E T,k A Q B,k B D F,k A R D,k D K B,k E O S,k E Q B,k F A D,k E D O,k E R G,k A G D,k B I T,k D Q J,k B F G,k A G G,k F R G,k F Q B,k F G F,k E R D,k F A G,k F R K,k F G S,k G T S,k F O B,k D F G,k G T T,k A F E,k B R K,k B I L,k F T J,k E R L]), ([P E J K,P R S T],[k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M T,k G R S,k G T K,k I A A,k A Q J,k D K E,k B I B,k A O G,k A A L,k B F T,k B I D,k A J O,k B I S,k D A L,k B G I,k B D Q,k D O R,k D S K,k E B D,k E B O,k G E A,k B D O,k F M S,k F M T,k F O B,k B R Q,k A D E,k A E T,k A Q B,k B F Q,k D G R,k G E O,k G E R,k B K R,k B K S,k D A E,k D F G,k E Q G,k A O Q,k D K B,k D I E,k D J L,k E I Q,k E E R,k E F O,k D I M,k D O F,k E K L,k F R K,k G M B,k B T E,k F L F,k B R K,k F S T,k F M L,k E L J,k G M E,k E J S,k G B A,k B S E]),
  ([N J K M,P R S T],[k A A A,k A A B,k A A J,k A A M,k G M T,k G R S,k G T K,k I A A,k I A B,k B D B,k B D R,k B I B,k B A K,k D D T,k D F G,k A A L,k B I D,k B S L,k B A J,k B A L,k D S K,k G E A,k E R D,k A E T,k B D F,k A E O,k E D O,k E L O,k B S I,k G T M,k F Q T,k G E R,k D A R]), ([P F G J,P R S T],[k A A A,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G F A,k G M T,k G R S,k G T K,k I A A,k I A D,k D K E,k B I B,k A A L,k B F T,k B I D,k A J O,k B I S,k D A L,k D S G,k E D F,k G E F,k B G I,k B D Q,k D O R,k D S K,k E B D,k E B O,k G E A,k B E E,k G D J,k B J D,k D I E,k D J L,k G E E,k B D O,k F S I,k F S O,k A Q B,k E D G,k E D O,k B B O,k E R T,k D I S,k B R R,k B F G,k E R S,k B E I,k A M F,k F M L,k G K Q,k E D K,k E L O,k A K A,k D A R,k B S I,k B J E,k F M S,k F Q T,k B F M,k D B G,k D G R,k D K B,k E O G,k G M B,k D R M,k B T E,k F L F,k F T S,k B R K,k E S B,k F S T,k B J I,k F R K,k E J T,k E O I]),
  ([P E G J,P E J O,N A I O,P B D K,P D K L,N F K M,N E I O,N D G J,P F K L,N F G J,N B I O,P G J O,P J L O],[k A A E,k A A G,k A A M,k E S F,k F M Q,k D J T,k B T B,k D A G,k F A T,k F O D,k B K O,k E O I,k E D S,k E J T]), ([N E G J,P E F K,P R S T,P L Q R,P E G I,P F K L,N D E K],[k A A A,k A A F,k A A J,k A A K,k A A M,k A A O,k G R S,k G T K,k I A A,k I A D,k F L D,k B G G,k B S F,k D E A,k A A L,k B I D,k A J O,k E D F,k G E E,k E D K,k D S K,k D Q E,k D Q F,k B J D,k D I E,k E R B,k E S M,k G B T,k G D G,k E R T,k F Q O,k F G R,k B T S,k B I Q,k E M K]),
  ([N G K M,P D K L,P F K L,P R S T,P L Q R,P E G I,N D E K],[k A A A,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G R S,k G T K,k I A A,k I A D,k I A E,k D J F,k B G G,k B A I,k A A L,k A K B,k B K R,k D A Q,k G D J,k G E E,k A R R,k D O R,k D S K,k E B D,k A K A,k G E J,k E D O,k A S B,k B J E,k B F F,k D F R,k B R S,k E K K,k I A G,k A G A,k I A F,k B S Q]), ([P E G J,P D K L,N E G K,P R S T,P F K L],[k A A A,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G R S,k G T K,k I A A,k I A D,k I A E,k D J T,k D K E,k A A L,k B F T,k B I D,k D S G,k E D F,k B T B,k B G I,k D O R,k D S K,k E B D,k G D J,k E L O,k D I E,k G E E,k E D O,k A G E,k A T R,k F M Q,k B F G,k D F R,k D F K,k G I J,k A O L,k E S F,k F O D,k F A T,k A O K,k E A R,k B J L,k B I O,k B B S,k E J T,k E R I,k E R M,k E O I,k F S S,k B J E,k A I T]),
  ([N K L O,P R S T],[k A A A,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G M T,k G R S,k G T J,k I A D,k I A E,k D K E,k B I B,k D B I,k D F A,k D G S,k A A L,k B F T,k B I D,k E B L,k A R M,k B G I,k B D Q,k D S K,k E B D,k E B R,k G E A,k B R M,k A R L,k B F Q,k G E E,k B D O,k A E T,k G J G,k B R R,k D K B,k E O S,k E A M,k F M L,k I A I,k F M T,k I A J,k G J J,k I A G,k G B T,k B R S,k F T A]), ([P F K L,P D E G,P R S T],[k A A A,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k G R S,k G T K,k I A D,k I A E,k I A K,k D J T,k D K E,k A A L,k B I D,k D S G,k A R M,k D F I,k F S F,k D S K,k E A E,k E B D,k E B R,k E L O,k A R L,k B D T,k E B S,k E R B,k F F E,k F M M,k B R R,k B F G,k A F K,k B R S,k F M F,k G J J,k G J A,k G B F,k B T K]),
  ([N G O R,P A E G,P K L O,N B G K,N B I O,N A I O,P G J O,P D F K,N A B D,N D E M,N D E F,P F M Q,N E G O,P K M R],[k A A E,k A A F,k A A G,k A A M,k F Q Q,k D K E,k B B S,k F O M,k A F Q,k B K D,k B I Q,k E M K,k E K E,k A B D,k E G L,k B J Q,k B S S,k E S G]), ([N E G J,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A M,k A A O,k G F A,k G R S,k G T K,k I A A,k I A D,k I A K,k B L I,k B S F,k A A L,k B I D,k D A L,k E D F,k G D I,k I A L,k D O R,k D S K,k E B R,k D F E,k D I E,k E D O,k A T L,k B T R,k E R B,k E S O,k A R D,k D E G,k D I B,k E R G,k I A M,k D S D,k G D G,k A E M,k D Q F,k E M J,k F M D,k B S S]),
  ([N F K L,P R S T],[k A A A,k A A B,k A A E,k A A F,k A A G,k A A J,k A A K,k A A M,k A A O,k G R S,k G T K,k I A A,k I A D,k I A E,k I A K,k I A O,k A S R,k B T R,k D G Q,k D K E,k A A L,k B I D,k D A L,k D S G,k E D F,k G D I,k D G J,k B D Q,k D S K,k E B D,k E L O,k D I E,k E D O,k B D O,k F M Q,k F M S,k A G E,k A T R,k B F G,k D F R,k D F K,k B K E,k G I J,k E S F,k G E K,k E M B,k B I Q,k F D B,k F G K,k D M E,k F R I]), ([P R S T],[k A A F,k A A G,k A A J,k A A M,k A A O,k G R S,k G T K,k I A E,k I A K,k I A O,k I A Q,k D K E,k A A L,k B T B,k F S F,k D S K,k E A E,k E B D,k A O L,k F F E,k F M M,k E A R,k B I O,k B R S,k B B S,k E R I,k F S S]),
  ([N D E F,P F K L,P B D F],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k A A L,k D K F,k E D F,k G E O,k E A S,k E B K,k B R M,k E A I,k F S M,k A T B,k B T J,k A T A,k E L K,k B R S,k D R L,k F M M]), ([N F I O,N D K L,N A B D,P D E F,P F G K],[k A A A,k A A B,k A A E,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k A K T,k F B O,k D B F,k D B I,k A A L,k D F F,k D K F,k A L A,k B J A,k B E A,k D S E,k F S J,k F S M,k E D F,k D R B,k E D I,k D E I,k D D B,k E L M,k B I E,k B I K,k F B S,k F E J,k F K E,k G B R,k E D D,k D E L,k G E S])
]
private def rsF13 : List (List Lit × List Cid) := [
  ([P F I O,P D E J,N A B D],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k A A L,k D K F,k D R S,k D T L,k E D F,k G E O,k D D T,k E B K,k E L L,k E T J,k B I E]), ([N F I O,N D F K,N A B D,P D E F],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k B I O,k A A L,k D K F,k E D F,k G E O,k B A K,k D F G,k D S E,k F S M,k B A J,k E L Q,k A I L,k A T B,k B T J,k B T E,k A L D,k A T A,k I A T,k A L B,k B K O,k B J E,k E E T,k E S A,k D M A]),
  ([P F K L,N A B D],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k A A L,k D K F,k E D F,k G E O,k E A A,k B J A,k D R B,k F F E,k B I O,k I A S,k A D G,k I B B,k A S M,k I B A,k A S L,k B S L,k D R J,k F M E]), ([P D E F,N A B D],[k A A A,k A A B,k A A E,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k I B D,k B D B,k A A L,k D J O,k D K F,k A S R,k B L T,k D D K,k D G S,k B D A,k E D F,k A S G,k A S S,k B E A,k D S E,k E A A,k D F G,k A S I,k A M Q,k E D I,k B J A,k E T L,k A B S,k D R B,k A M K,k D O J,k F E E,k I A T,k G A F,k B L D,k E F B,k E G I,k D M A,k E S A]),
  ([P B D F,N A B I,N D E F,P D F J],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k I A S,k A A L,k D K F,k D G S,k E D F,k D S E,k E A S,k D F G,k E E T,k E L K,k E L Q,k D R L,k B K K,k F O A,k B S L,k F L J,k E E S,k B K B]), ([N A B I,N A B D],[k A A A,k A A B,k A A E,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k I B D,k I B E,k A A L,k D K F,k A S R,k B L T,k B T R,k D G S,k E D F,k A S S,k B E A,k D S E,k E A A,k D F G,k A I M,k E D I,k B J A,k E F E,k I B F,k D R B,k A B R,k B I L,k F F O,k F E R,k F B T,k G B R,k B L S]),
  ([N B D F,N A B D],[k A A A,k A A B,k A A E,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k A A S,k B I L,k B I R,k I B D,k I B E,k I B G,k A A L,k D I F,k D K F,k D G O,k D G S,k B I D,k A A T,k D L T,k D M A,k E D F,k B E A,k E A S,k D M O,k B A K,k D D T,k D F G,k E D I,k F F O,k B A J,k E L O,k E T I,k A L D,k F B T,k B S I,k D Q I,k A L B,k B J S,k F M S,k B J E,k D F S,k E S A,k E S J,k F K F,k G B R,k E D D,k D G D,k G E S]), ([N A B D],[k A A A,k A A B,k A A E,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k I B D,k I B E,k I B G,k I B I,k A A L,k D J O,k D K F,k A S R,k B T R,k D G S,k D L T,k D M A,k E D F,k A S S,k B E A,k E A S,k E R K,k D F G,k A I M,k E D I,k E L Q,k E L K,k G A F,k A I I,k D R L,k B R L,k F O A,k F M I,k F L J,k G B R,k B T G]),
  ([P B D E],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k I B J,k A A L,k D K F,k E D F,k G E O,k D O L,k E A S,k E G A,k B S L,k F O A,k D O E,k F R L,k E F M,k D K R,k B Q A,k F D R]), ([N G M Q,P E F Q,N F G M],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k I B K,k B L S,k B Q T,k D G B,k D G D,k A A L,k D I F,k D K D,k E D F,k G E O,k E D A,k D F G,k E A A,k B F L,k E L E,k E F K,k G E S,k D T E,k D M O,k E D D,k A Q L,k F R D,k A Q K,k F E M,k B M T]),
  ([N F G K],[k A A A,k A A B,k A A E,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k I B J,k D F S,k A A L,k D K F,k E D F,k G E O,k B A K,k D A E,k D F G,k D O L,k E A A,k B A J,k E G D,k B L Q,k B O R,k E F K,k F F J,k D M O]), ([P D I O],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k I B J,k I B K,k I B M,k A A L,k D K D,k D K F,k A R M,k A K Q,k D L G,k D M O,k E D A,k E D F,k G E O,k A K O,k D D T,k D O L,k E A A,k E A S,k E B K,k D L M,k A B K,k E F K,k E L I,k B M M,k B K S,k D T B,k F E A,k F O A,k A E F,k A G M,k B Q O,k B O G,k D T G,k E F J,k D T L,k B J M,k B J Q,k F S M,k E Q T,k D D B,k F Q D,k E L G,k B L S,k B J I,k F L J]),
  ([P F G M],[k A A A,k A A B,k A A E,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k I B J,k I B K,k I B O,k A A L,k D J O,k D K F,k E D F,k G E O,k B E A,k D O L,k E A S,k E B K,k F F O,k E D I,k B M M,k B Q A,k F B T,k D T B,k E F R,k F O A,k D O J,k F L J,k F S M,k B M D,k A T B,k B T J,k A T A,k E G B,k B O F,k B O K,k G A F,k F F E,k F E E,k D D K]), ([],[k A A A,k A A B,k A A F,k A A J,k A A K,k A A M,k A A O,k I A R,k I B J,k I B K,k I B M,k I B O,k I B Q,k A A L,k D K F,k A R M,k E D F,k G E O,k B E A,k D O L,k E A A,k E B K,k F F O,k E D I,k B Q A,k E F R,k D O J,k F S M,k B T J,k E G B,k B O E,k F E R,k G B R,k D B T,k I B L,k E T L,k B M J])
]

private def rupStepsF : StepTree := .node (.node (.node (.leaf rsF0) (.node (.leaf rsF1) (.leaf rsF2))) (.node (.node (.leaf rsF3) (.leaf rsF4)) (.node (.leaf rsF5) (.leaf rsF6)))) (.node (.node (.leaf rsF7) (.node (.leaf rsF8) (.leaf rsF9))) (.node (.node (.leaf rsF10) (.leaf rsF11)) (.node (.leaf rsF12) (.leaf rsF13))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_F : checkProof initClausesF origSpecsF rupStepsF = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [P Q R S] := ⟨P Q R S, List.Mem.head _, p4.1⟩
  have he5 : EvalCl fn [P M O Q] := ⟨P M O Q, List.Mem.head _, p4.2⟩
  have he6 : EvalCl fn [N O R S,N D E F] := by by_contra hne; exact p5 ⟨(by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨N D E F, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [N O R S] := ⟨N O R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 11 13 14 <;> first | rfl | exact absurd hv p6⟩
  have he8 : EvalCl fn [P L O R] := ⟨P L O R, List.Mem.head _, p7⟩
  have he9 : EvalCl fn [N G J K,N I O R] := by by_contra hne; exact p8 ⟨(by cases hv : fn 5 7 8 <;> first | rfl | exact absurd ⟨N G J K, by simp, hv⟩ hne), (by cases hv : fn 6 11 13 <;> first | rfl | exact absurd ⟨N I O R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [P G J K] := ⟨P G J K, List.Mem.head _, p9⟩
  cases hsp : fn 8 10 12 with
  | true =>
    have hspE : EvalCl fn [P K M Q] := ⟨P K M Q, List.Mem.head _, hsp⟩
    have hinitT : ∀ cl ∈ initClausesT, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesT, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact he0
      · exact he1
      · exact he2
      · exact he3
      · exact he4
      · exact he5
      · exact he6
      · exact he7
      · exact he8
      · exact he9
      · exact he10
      · exact hspE
    exact checkProof_sound (mono_of_packet hp) hnc hinitT cert_ok_T
  | false =>
    have hspE : EvalCl fn [N K M Q] := ⟨N K M Q, List.Mem.head _, hsp⟩
    have hinitF : ∀ cl ∈ initClausesF, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesF, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact he0
      · exact he1
      · exact he2
      · exact he3
      · exact he4
      · exact he5
      · exact he6
      · exact he7
      · exact he8
      · exact he9
      · exact he10
      · exact hspE
    exact checkProof_sound (mono_of_packet hp) hnc hinitF cert_ok_F

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2.main
