/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.CodeEvaluation
public import EffectiveDML.Unipotent.RationalDefs
import Mathlib.Algebra.BigOperators.Fin

/-! # Primitive recursive tests for common-denominator rational orbit codes -/

@[expose] public section
namespace EffectiveDML

open Code

variable {k : ℕ} {A : Type} [Primcodable A]

private theorem prDen {z : A → RationalHitCode k} (hz : Primrec z) :
    Primrec fun a => rationalDen (z a) := Primrec.succ.comp (Primrec.fst.comp hz)

/-- Subtract the common denominator only from diagonal entries of the numerator. -/
private def scaledDisplacement (d q : ℕ) (M : MatCode) : MatCode :=
  table d fun i j => sub (entry M i j) (if i = j then (q,0) else (0,0))

private theorem read_scaledDisplacement (d q M) :
    readMat d (scaledDisplacement d q M) = readMat d M - (q : ℕ) := by
  ext i j
  simp only [scaledDisplacement, read_table, val_sub, Matrix.sub_apply, Matrix.natCast_apply]
  by_cases h : i = j <;> simp [Fin.val_inj, h, readMat, signedVal]

private theorem prScaledDisplacement {d q : A → ℕ} {M : A → MatCode}
    (hd : Primrec d) (hq : Primrec q) (hM : Primrec M) :
    Primrec fun a => scaledDisplacement (d a) (q a) (M a) :=
  prTable hd (prSub (prEntry ((hM.comp .fst).comp .fst) (Primrec.snd.comp .fst) .snd)
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .fst) .snd)
      (((hq.comp .fst).comp .fst).pair (.const 0)) (.const (0,0))))

private theorem prScaledNilpotence {d q : A → ℕ} {M : A → MatCode}
    (hd : Primrec d) (hq : Primrec q) (hM : Primrec M) :
    PrimrecPred fun a => (readMat (d a) (M a) - (q a : ℕ)) ^ d a = 0 := by
  have empty (n : ℕ) : readMat n [] = 0 := by ext; simp [readMat, entry, signedVal]
  exact (prMatEq hd (prMpow hd (prScaledDisplacement hd hq hM) hd) (.const [])).of_eq
    fun _ => by simp [read_scaledDisplacement, empty]

/-- Validity of a rational code, uniformly in the common denominator,
matrix numerators, and hyperplane row. -/
theorem primrecPred_rationalValidHit (k : ℕ) : PrimrecPred (@rationalValidHit k) := by
  have rowZero : PrimrecPred fun z : RationalHitCode k => rowAt z.2 = 0 := by
    apply (prAllFin (prDim (k := k) Primrec.snd) (prEqual
      ((Primrec.list_getD (0,0)).comp (prRow (Primrec.snd.comp .fst)) .snd)
      (.const (0,0))).primrecRel).of_eq
    intro z
    simp only [equal_iff, val_nat, Nat.cast_zero]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  refine rowZero.not.and (PrimrecPred.and ?_ ?_)
  · exact prAllFixed (prScaledNilpotence (prDim (Primrec.snd.comp .fst)) (prDen .fst)
      (prGenerator (Primrec.snd.comp .fst) .snd)).primrecRel
  · apply prAllFixed
    change PrimrecPred (fun x : RationalHitCode k × Fin k =>
      ∀ j, Commute (matrixAt x.1.2 x.2) (matrixAt x.1.2 j))
    apply prAllFixed
    change PrimrecPred (fun x : ((RationalHitCode k × Fin k) × Fin k) =>
      Commute (matrixAt x.1.1.2 x.1.2) (matrixAt x.1.1.2 x.2))
    have hu : Primrec (fun x : (RationalHitCode k × Fin k) × Fin k => x.1.1.2) :=
      (Primrec.snd.comp .fst).comp .fst
    have hd := prDim hu
    have hM := prGenerator hu (Primrec.snd.comp .fst)
    have hN := prGenerator hu Primrec.snd
    exact (prMatEq hd (prMmul hd hM hN) (prMmul hd hN hM)).of_eq
      fun _ => by simp only [read_mmul]; rfl

private theorem prStepCount {n : A → Fin k → ℕ} (hn : Primrec n) :
    Primrec fun a => ∑ i, n a i := by
  have hl := Primrec.list_ofFn fun i : Fin k => Primrec.fin_app.comp hn (.const i)
  have h := Primrec.list_foldr hl (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  exact h.of_eq fun a => by simp [← List.sum_eq_foldr, List.sum_ofFn]

/-- Grid matching with the denominator cleared at each grid point. The exponent
is the sum of all coordinates of that point. -/
theorem primrecPred_rationalGridMatch (k : ℕ) :
    PrimrecPred fun x : PolyCode k × RationalHitCode k × ℕ =>
      rationalGridMatch x.1 x.2.1 x.2.2 := by
  let Input := PolyCode k × RationalHitCode k × ℕ
  have hz : Primrec (fun x : Input => x.2.1) := Primrec.fst.comp .snd
  have hu := Primrec.snd.comp hz
  have width : Primrec fun x : Input => gridWidth x.1 x.2.1.2 :=
    Primrec.nat_max.comp (Primrec.succ.comp (prDegree.comp .fst)) (prDim hu)
  apply prAllBox (P := fun x n => evalCode x.1 n * (rationalDen x.2.1 : ℤ) ^ (∑ i, n i) =
    (x.2.2 : ℤ) * orbitValue x.2.1.2 n) width
  change PrimrecPred (fun y : Input × (Fin k → ℕ) =>
    evalCode y.1.1 y.2 * (rationalDen y.1.2.1 : ℤ) ^ (∑ i, y.2 i) =
      (y.1.2.2 : ℤ) * orbitValue y.1.2.1.2 y.2)
  have hpow : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have factor := hpow.comp ((prDen hz).comp Primrec.fst)
    (prStepCount (Primrec.snd (α := Input) (β := Fin k → ℕ)))
  apply (prEqual (prMul (prEval (Primrec.fst.comp .fst) Primrec.snd) (factor.pair (.const 0)))
    (prMul (((Primrec.snd.comp .snd).comp .fst).pair (.const 0))
      (prOrbit (hu.comp .fst) Primrec.snd))).of_eq
  intro y
  simp only [equal_iff, val_mul, val_nat, val_eval, val_orbit, Nat.cast_pow]

theorem computablePred_rationalValidHit (k : ℕ) : ComputablePred (@rationalValidHit k) :=
  (primrecPred_rationalValidHit k).computablePred

theorem computablePred_rationalGridMatch (k : ℕ) :
    ComputablePred fun x : PolyCode k × RationalHitCode k × ℕ =>
      rationalGridMatch x.1 x.2.1 x.2.2 :=
  (primrecPred_rationalGridMatch k).computablePred

end EffectiveDML
