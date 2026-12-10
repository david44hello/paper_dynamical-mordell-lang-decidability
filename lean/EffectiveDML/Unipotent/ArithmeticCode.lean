/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-! # Primitive recursive arithmetic on signed pairs and bounded tables -/

@[expose] public section
namespace EffectiveDML.Code

variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

def add (a b : Signed) : Signed := (a.1 + b.1, a.2 + b.2)
def sub (a b : Signed) : Signed := (a.1 + b.2, a.2 + b.1)
def mul (a b : Signed) : Signed :=
  (a.1*b.1 + a.2*b.2, a.1*b.2 + a.2*b.1)
def equal (a b : Signed) : Prop := a.1 + b.2 = b.1 + a.2

@[simp] theorem val_add (a b) : signedVal (add a b) = signedVal a + signedVal b := by
  simp [signedVal, add]; ring
@[simp] theorem val_sub (a b) : signedVal (sub a b) = signedVal a - signedVal b := by
  simp [signedVal, sub]; ring
@[simp] theorem val_mul (a b) : signedVal (mul a b) = signedVal a * signedVal b := by
  simp [signedVal, mul]; ring
@[simp] theorem val_nat (n : ℕ) : signedVal (n,0) = n := by simp [signedVal]
theorem equal_iff (a b) : equal a b ↔ signedVal a = signedVal b := by
  unfold equal signedVal
  omega

theorem prAdd {a b : A → Signed} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => add (a x) (b x) :=
  (Primrec.nat_add.comp (Primrec.fst.comp ha) (Primrec.fst.comp hb)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp ha) (Primrec.snd.comp hb))
theorem prSub {a b : A → Signed} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => sub (a x) (b x) :=
  (Primrec.nat_add.comp (Primrec.fst.comp ha) (Primrec.snd.comp hb)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp ha) (Primrec.fst.comp hb))
theorem prMul {a b : A → Signed} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => mul (a x) (b x) :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp ha) (Primrec.fst.comp hb))
    (Primrec.nat_mul.comp (Primrec.snd.comp ha) (Primrec.snd.comp hb))).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp ha) (Primrec.snd.comp hb))
      (Primrec.nat_mul.comp (Primrec.snd.comp ha) (Primrec.fst.comp hb)))
theorem prEqual {a b : A → Signed} (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => equal (a x) (b x) :=
  Primrec.eq.comp (Primrec.nat_add.comp (Primrec.fst.comp ha) (Primrec.snd.comp hb))
    (Primrec.nat_add.comp (Primrec.fst.comp hb) (Primrec.snd.comp ha))

def sum (l : List Signed) : Signed := l.foldr add (0,0)
def prod (l : List Signed) : Signed := l.foldr mul (1,0)

@[simp] theorem val_sum (l) : signedVal (sum l) = (l.map signedVal).sum := by
  induction l with
  | nil => simp [sum, signedVal]
  | cons a l ih => simpa [sum, List.foldr_cons] using congrArg (signedVal a + ·) ih
@[simp] theorem val_prod (l) : signedVal (prod l) = (l.map signedVal).prod := by
  induction l with
  | nil => simp [prod, signedVal]
  | cons a l ih => simpa [prod, List.foldr_cons] using congrArg (signedVal a * ·) ih

theorem prSum : Primrec sum := Primrec.list_foldr .id (.const _) <|
  (prAdd (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
theorem prProd : Primrec prod := Primrec.list_foldr .id (.const _) <|
  (prMul (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂

def tab {T : Type} (d : ℕ) (f : ℕ → T) := (List.range d).map f

theorem tab_eq_ofFn {T : Type} (d : ℕ) (f : ℕ → T) :
    tab d f = List.ofFn (fun i : Fin d => f i) := by
  apply List.ext_getElem <;> simp [tab]

@[simp] theorem get_tab {T : Type} (d : ℕ) (f : ℕ → T) (i : Fin d) (z : T) :
    (tab d f).getD i z = f i := by
  rw [tab_eq_ofFn, List.getD_eq_getElem _ _ (by simp)]
  simp

theorem prTab {d : A → ℕ} {f : A → ℕ → B} (hd : Primrec d) (hf : Primrec₂ f) :
    Primrec fun a => tab (d a) (f a) := Primrec.list_map (Primrec.list_range.comp hd) hf

theorem prAllFin {d : A → ℕ} {P : A → ℕ → Prop} (hd : Primrec d) (hP : PrimrecRel P) :
    PrimrecPred fun a => ∀ i : Fin (d a), P a i := by
  have H := hP.swap.forall_mem_list.comp (Primrec.list_range.comp hd) Primrec.id
  apply H.of_eq
  intro a
  simp only [List.mem_range, Function.swap]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩

theorem prAllFixed {k : ℕ} {P : A → Fin k → Prop} (hP : PrimrecRel P) :
    PrimrecPred fun a => ∀ i, P a i := by
  apply (hP.swap.forall_mem_list.comp (.const (List.finRange k)) Primrec.id).of_eq
  simp [Function.swap]

theorem prFinFun {k : ℕ} {f : A → Fin k → B} (h : ∀ i, Primrec fun a => f a i) :
    Primrec f := Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr h).swap

theorem prAllBox {k : ℕ} {d : A → ℕ} {P : A → (Fin k → ℕ) → Prop}
    (hd : Primrec d) (hP : PrimrecRel P) :
    PrimrecPred fun a => ∀ t : Fin k → Fin (d a), P a (fun i => (t i).val) := by
  induction k generalizing A with
  | zero =>
    apply (hP.comp Primrec.id (.const (fun _ => 0))).of_eq
    intro a
    constructor
    · intro h t
      convert h using 1
      rfl
    · intro h
      convert h (fun i => i.elim0) using 1
      rfl
  | succ k ih =>
    let Q (a : A × ℕ) (v : Fin k → ℕ) := P a.1 (Fin.cons a.2 v)
    have hQ : PrimrecRel Q := by
      apply hP.comp (Primrec.fst.comp .fst)
      apply prFinFun
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Primrec.snd.comp .fst
      · simpa only [Fin.cons_succ, id_eq] using (Primrec.fin_app.comp (Primrec.snd (α := A × ℕ)) (.const j) : Primrec fun x : (A × ℕ) × (Fin k → ℕ) => x.2 j)
    have H := ih (hd.comp Primrec.fst) hQ
    apply (prAllFin hd H.primrecRel).of_eq
    intro a
    constructor
    · intro h t
      have h' := h (t 0) (fun j => t j.succ)
      change P a (Fin.cons _ _) at h'
      convert h' using 1
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    · intro h i t
      convert h (Fin.cons i t) using 1
      funext j
      exact Fin.cases rfl (fun _ => rfl) j

end EffectiveDML.Code
