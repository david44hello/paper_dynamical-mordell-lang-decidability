/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.ArithmeticCode
import Mathlib.Algebra.BigOperators.Fin

/-! # Bounded matrix arithmetic on raw, possibly ragged, lists -/

@[expose] public section
namespace EffectiveDML.Code

variable {A : Type} [Primcodable A]

def entry (M : MatCode) (i j : ℕ) := (M.getD i []).getD j (0,0)
def readMat (d : ℕ) (M : MatCode) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => signedVal (entry M i j)
def table (d : ℕ) (f : ℕ → ℕ → Signed) : MatCode := tab d fun i => tab d (f i)
def sumTab (d : ℕ) (f : ℕ → Signed) := sum (tab d f)

theorem prEntry {M : A → MatCode} {i j : A → ℕ} (hM : Primrec M)
    (hi : Primrec i) (hj : Primrec j) : Primrec fun x => entry (M x) (i x) (j x) :=
  (Primrec.list_getD _).comp ((Primrec.list_getD []).comp hM hi) hj

theorem prTable {d : A → ℕ} {f : A → ℕ → ℕ → Signed} (hd : Primrec d)
    (hf : Primrec fun x : (A × ℕ) × ℕ => f x.1.1 x.1.2 x.2) :
    Primrec fun a => table (d a) (f a) :=
  prTab hd (prTab (hd.comp .fst) hf.to₂).to₂

theorem prSumTab {d : A → ℕ} {f : A → ℕ → Signed} (hd : Primrec d)
    (hf : Primrec₂ f) : Primrec fun a => sumTab (d a) (f a) := prSum.comp (prTab hd hf)

@[simp] theorem read_table (d f) (i j : Fin d) :
    readMat d (table d f) i j = signedVal (f i j) := by simp only [readMat, entry, table, get_tab]

@[simp] theorem val_sumTab (d f) : signedVal (sumTab d f) = ∑ i : Fin d, signedVal (f i) := by
  simp [sumTab, tab_eq_ofFn, List.sum_ofFn]

def delta (i j : ℕ) : Signed := if i = j then (1,0) else (0,0)
def ident (d : ℕ) := table d delta
def displacement (d : ℕ) (M : MatCode) := table d fun i j => sub (entry M i j) (delta i j)
def mmul (d : ℕ) (M N : MatCode) :=
  table d fun i j => sumTab d fun l => mul (entry M i l) (entry N l j)
def mpow (d : ℕ) (M : MatCode) (n : ℕ) : MatCode :=
  n.rec (ident d) (fun _ P => mmul d P M)
def mprod (d : ℕ) (l : List MatCode) := l.foldr (mmul d) (ident d)

theorem prDelta {i j : A → ℕ} (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => delta (i a) (j a) := Primrec.ite (Primrec.eq.comp hi hj) (.const _) (.const _)

theorem prIdent {d : A → ℕ} (hd : Primrec d) : Primrec fun a => ident (d a) :=
  prTable hd (prDelta (Primrec.snd.comp .fst) .snd)

theorem prDisplacement {d : A → ℕ} {M : A → MatCode} (hd : Primrec d) (hM : Primrec M) :
    Primrec fun a => displacement (d a) (M a) :=
  prTable hd (prSub (prEntry ((hM.comp .fst).comp .fst) (Primrec.snd.comp .fst) .snd)
    (prDelta (Primrec.snd.comp .fst) .snd))

theorem prMmul {d : A → ℕ} {M N : A → MatCode} (hd : Primrec d) (hM : Primrec M)
    (hN : Primrec N) : Primrec fun a => mmul (d a) (M a) (N a) :=
  prTable hd (prSumTab ((hd.comp .fst).comp .fst) (prMul
    (prEntry (((hM.comp .fst).comp .fst).comp .fst) ((Primrec.snd.comp .fst).comp .fst) .snd)
    (prEntry (((hN.comp .fst).comp .fst).comp .fst) .snd (Primrec.snd.comp .fst))).to₂)

theorem prMpow {d n : A → ℕ} {M : A → MatCode} (hd : Primrec d) (hM : Primrec M)
    (hn : Primrec n) : Primrec fun a => mpow (d a) (M a) (n a) :=
  Primrec.nat_rec' hn (prIdent hd)
    (prMmul (hd.comp .fst) (Primrec.snd.comp .snd) (hM.comp .fst)).to₂

theorem prMprod {d : A → ℕ} {l : A → List MatCode} (hd : Primrec d) (hl : Primrec l) :
    Primrec fun a => mprod (d a) (l a) := Primrec.list_foldr hl (prIdent hd)
      (prMmul (hd.comp .fst) (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂

theorem val_delta (d) (i j : Fin d) : signedVal (delta i j) =
    (1 : Matrix (Fin d) (Fin d) ℤ) i j := by
  by_cases h : i = j <;> simp [delta, Matrix.one_apply, Fin.val_inj, h, signedVal]

@[simp] theorem read_ident (d) : readMat d (ident d) = 1 := by
  ext i j
  exact (read_table ..).trans (val_delta d i j)

@[simp] theorem read_displacement (d M) : readMat d (displacement d M) = readMat d M - 1 := by
  ext i j
  simp only [displacement, read_table, val_sub, val_delta, Matrix.sub_apply]
  rfl

@[simp] theorem read_mmul (d M N) : readMat d (mmul d M N) = readMat d M * readMat d N := by
  ext i j
  simp only [mmul,read_table,val_sumTab,val_mul,Matrix.mul_apply]
  rfl

@[simp] theorem read_mpow (d M n) : readMat d (mpow d M n) = readMat d M ^ n := by
  induction n with
  | zero => simp [mpow]
  | succ n ih =>
    change readMat d (mmul d (mpow d M n) M) = _
    rw [read_mmul, ih, pow_succ]

@[simp] theorem read_mprod (d l) : readMat d (mprod d l) = (l.map (readMat d)).prod := by
  induction l with
  | nil => simp [mprod]
  | cons M l ih =>
    change readMat d (mmul d M (mprod d l)) = _
    simp [ih]

theorem prMatEq {d : A → ℕ} {M N : A → MatCode} (hd : Primrec d) (hM : Primrec M)
    (hN : Primrec N) : PrimrecPred fun a => readMat (d a) (M a) = readMat (d a) (N a) := by
  have H := prAllFin hd (prAllFin (hd.comp .fst) (prEqual
    (prEntry ((hM.comp .fst).comp .fst) (Primrec.snd.comp .fst) .snd)
    (prEntry ((hN.comp .fst).comp .fst) (Primrec.snd.comp .fst) .snd)).primrecRel).primrecRel
  apply H.of_eq
  intro a
  simp only [equal_iff]
  exact ⟨fun h => Matrix.ext h, fun h i j => congrFun (congrFun h i) j⟩

end EffectiveDML.Code
