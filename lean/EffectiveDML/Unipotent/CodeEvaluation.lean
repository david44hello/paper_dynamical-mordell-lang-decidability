/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.CodeMatrix
import Mathlib.Algebra.BigOperators.Fin

/-! # Exact signed-pair evaluations of polynomials and matrix orbits -/

@[expose] public section
namespace EffectiveDML.Code

variable {k : ℕ} {A : Type} [Primcodable A]

theorem prDim {u : A → HitCode k} (hu : Primrec u) : Primrec fun a => dim (u a) :=
  Primrec.succ.comp (Primrec.fst.comp hu)

theorem prGenerator {u : A → HitCode k} {i : A → Fin k} (hu : Primrec u) (hi : Primrec i) :
    Primrec fun a => (u a).2.1 (i a) :=
  Primrec.fin_app.comp (Primrec.fst.comp (Primrec.snd.comp hu)) hi

theorem prRow {u : A → HitCode k} (hu : Primrec u) : Primrec fun a => (u a).2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hu))

theorem prVector {u : A → HitCode k} (hu : Primrec u) : Primrec fun a => (u a).2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hu))

private theorem prMaxList : Primrec (fun l : List ℕ => l.foldl max 0) :=
  Primrec.list_foldl .id (.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂

theorem prDegree : Primrec (@coordDegree k) :=
  prMaxList.comp (Primrec.list_map Primrec.id
    (prMaxList.comp (Primrec.list_ofFn fun i =>
      Primrec.fin_app.comp (Primrec.snd.comp .snd) (.const i))).to₂)

def eval (p : PolyCode k) (n : Fin k → ℕ) : Signed :=
  sum (p.map fun t => mul t.1 (prod (List.ofFn fun i => (n i ^ t.2 i,0))))

theorem prEval {p : A → PolyCode k} {n : A → Fin k → ℕ} (hp : Primrec p) (hn : Primrec n) :
    Primrec fun a => eval (p a) (n a) := by
  have hpow : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  apply prSum.comp
  apply Primrec.list_map hp
  apply Primrec₂.mk
  apply prMul (Primrec.fst.comp .snd)
  apply prProd.comp
  apply Primrec.list_ofFn
  intro i
  exact (hpow.comp (Primrec.fin_app.comp (hn.comp .fst) (.const i))
    (Primrec.fin_app.comp (Primrec.snd.comp .snd) (.const i))).pair (.const 0)

@[simp] theorem val_eval (p : PolyCode k) (n) : signedVal (eval p n) = evalCode p n := by
  simp [eval, evalCode, List.map_map, Function.comp_def, List.prod_ofFn]

def orbitMatrix (u : HitCode k) (n : Fin k → ℕ) :=
  mprod (dim u) (List.ofFn fun i => mpow (dim u) (u.2.1 i) (n i))

theorem prOrbitMatrix {u : A → HitCode k} {n : A → Fin k → ℕ} (hu : Primrec u) (hn : Primrec n) :
    Primrec fun a => orbitMatrix (u a) (n a) :=
  prMprod (prDim hu) (Primrec.list_ofFn fun i =>
    prMpow (prDim hu) (prGenerator hu (.const i)) (Primrec.fin_app.comp hn (.const i)))

theorem read_orbitMatrix (u : HitCode k) (n) : readMat (dim u) (orbitMatrix u n) =
    (List.ofFn fun i => matrixAt u i ^ n i).prod := by
  simp [orbitMatrix, List.map_ofFn, Function.comp_def]
  rfl

/-- The two finite sums in the row-matrix-column product use the decoded dimension
for both bounds and the same padding entries as the input decoder. -/
def rowMatrixColumn (d : ℕ) (r : List Signed) (M : MatCode) (v : List Signed) :=
  sumTab d fun i => mul (r.getD i (0,0))
    (sumTab d fun j => mul (entry M i j) (v.getD j (0,0)))

theorem prRowMatrixColumn {d : A → ℕ} {r v : A → List Signed} {M : A → MatCode}
    (hd : Primrec d) (hr : Primrec r) (hM : Primrec M) (hv : Primrec v) :
    Primrec fun a => rowMatrixColumn (d a) (r a) (M a) (v a) :=
  prSumTab hd (prMul ((Primrec.list_getD _).comp (hr.comp .fst) .snd)
    (prSumTab (hd.comp .fst) (prMul
      (prEntry ((hM.comp .fst).comp .fst) (Primrec.snd.comp .fst) .snd)
      ((Primrec.list_getD _).comp ((hv.comp .fst).comp .fst) .snd)).to₂)).to₂

def orbit (u : HitCode k) (n : Fin k → ℕ) :=
  rowMatrixColumn (dim u) u.2.2.2 (orbitMatrix u n) u.2.2.1

theorem prOrbit {u : A → HitCode k} {n : A → Fin k → ℕ} (hu : Primrec u) (hn : Primrec n) :
    Primrec fun a => orbit (u a) (n a) :=
  prRowMatrixColumn (prDim hu) (prRow hu) (prOrbitMatrix hu hn) (prVector hu)

@[simp] theorem val_orbit (u : HitCode k) (n) : signedVal (orbit u n) = orbitValue u n := by
  simp only [orbit, rowMatrixColumn, val_sumTab, val_mul, orbitValue, ← read_orbitMatrix]
  rfl

end EffectiveDML.Code
