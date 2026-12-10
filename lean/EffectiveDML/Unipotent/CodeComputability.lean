/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.CodeEvaluation

/-! # Primitive recursive validity and interpolation-grid predicates -/

@[expose] public section
namespace EffectiveDML

open Code

private theorem read_empty (d : ℕ) : readMat d [] = 0 := by
  ext i j
  simp [readMat, entry, signedVal]

private theorem prNilpotence {A : Type} [Primcodable A] {d : A → ℕ} {M : A → MatCode}
    (hd : Primrec d) (hM : Primrec M) :
    PrimrecPred fun a => (readMat (d a) (M a) - 1) ^ d a = 0 :=
  (prMatEq hd (prMpow hd (prDisplacement hd hM) hd) (.const [])).of_eq
    fun _ => by simp [read_empty]

private theorem prCommute {A : Type} [Primcodable A] {d : A → ℕ} {M N : A → MatCode}
    (hd : Primrec d) (hM : Primrec M) (hN : Primrec N) :
    PrimrecPred fun a => Commute (readMat (d a) (M a)) (readMat (d a) (N a)) :=
  (prMatEq hd (prMmul hd hM hN) (prMmul hd hN hM)).of_eq
    fun _ => by simp only [read_mmul]; rfl

/-- Validity on all raw hyperplane orbit codes. Matrix operations use the
dimension field, and missing entries have value zero. -/
theorem primrecPred_validHit (k : ℕ) : PrimrecPred (@validHit k) := by
  have rowZero : PrimrecPred fun u : HitCode k => rowAt u = 0 := by
    apply (prAllFin (prDim (k := k) Primrec.id) (prEqual
      ((Primrec.list_getD (0,0)).comp (prRow Primrec.fst) Primrec.snd) (.const (0,0))).primrecRel).of_eq
    intro u
    simp only [equal_iff, val_nat, Nat.cast_zero]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  refine rowZero.not.and (PrimrecPred.and ?_ ?_)
  · exact prAllFixed (prNilpotence (prDim Primrec.fst) (prGenerator Primrec.fst .snd)).primrecRel
  · exact prAllFixed (prAllFixed (prCommute (prDim (Primrec.fst.comp .fst))
      (prGenerator (Primrec.fst.comp .fst) (Primrec.snd.comp .fst))
      (prGenerator (Primrec.fst.comp .fst) .snd)).primrecRel).primrecRel

/-- Grid matching, jointly primitive recursive in the polynomial, orbit code
and natural scale for every fixed generator count. -/
theorem primrecPred_gridMatch (k : ℕ) :
    PrimrecPred fun x : PolyCode k × HitCode k × ℕ => gridMatch x.1 x.2.1 x.2.2 := by
  have width : Primrec fun x : PolyCode k × HitCode k × ℕ => gridWidth x.1 x.2.1 :=
    Primrec.nat_max.comp (Primrec.succ.comp (prDegree.comp .fst))
      (prDim (Primrec.fst.comp .snd))
  apply prAllBox (P := fun x n => evalCode x.1 n = (x.2.2 : ℤ) * orbitValue x.2.1 n) width
  change PrimrecPred (fun z : (PolyCode k × HitCode k × ℕ) × (Fin k → ℕ) =>
    evalCode z.1.1 z.2 = (z.1.2.2 : ℤ) * orbitValue z.1.2.1 z.2)
  apply (prEqual (prEval (Primrec.fst.comp .fst) Primrec.snd)
    (prMul (((Primrec.snd.comp .snd).comp .fst).pair (.const 0))
      (prOrbit ((Primrec.fst.comp .snd).comp .fst) Primrec.snd))).of_eq
  intro x
  simp only [equal_iff, val_eval, val_mul, val_nat, val_orbit]

theorem computablePred_validHit (k : ℕ) : ComputablePred (@validHit k) :=
  (primrecPred_validHit k).computablePred

theorem computablePred_gridMatch (k : ℕ) :
    ComputablePred fun x : PolyCode k × HitCode k × ℕ => gridMatch x.1 x.2.1 x.2.2 :=
  (primrecPred_gridMatch k).computablePred

end EffectiveDML
