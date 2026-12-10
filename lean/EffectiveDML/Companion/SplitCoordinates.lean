/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Companion.Residues
public import Mathlib.Data.ZMod.Basic

/-! # Polynomial elimination of free and finite coordinates -/

@[expose] public section
noncomputable section
namespace EffectiveDML

open MvPolynomial

/-- The reverse algebraic step of Remark 4.11 with explicit split coordinate
data. Each torsion modulus divides the common exponent t. The output is a
single k-variable integer polynomial, even for a disconnected torsion target. -/
theorem split_coordinate_elimination {k r h D t : ℕ} (hD : 0 < D) (ht : 0 < t)
    (q : Fin h → ℕ) (hq : ∀ j, q j ∣ t)
    (free : Fin r → (Fin k → ℕ) → ℤ) (tors : Fin h → (Fin k → ℕ) → ℤ)
    (P : Fin r → MvPolynomial (Fin k) ℤ) (S : Fin h → MvPolynomial (Fin k) ℤ)
    (hP : ∀ j m, eval (fun i => (m i : ℤ)) (P j) = (D : ℤ) * free j m)
    (hS : ∀ j m, eval (fun i => (m i : ℤ)) (S j) = (D : ℤ) * tors j m)
    (target : Finset ((j : Fin h) → ZMod (q j))) :
    let good := Finset.univ.filter (fun a : Fin k → Fin (D*t) =>
      (fun j => (tors j (fun i => (a i).val) : ZMod (q j))) ∈ target)
    (∃ n : Fin k → ℕ, eval (fun i => (n i : ℤ)) (residuePolynomial P good) = 0) ↔
      ∃ m : Fin k → ℕ, (∀ j, free j m = 0) ∧ (fun j => (tors j m : ZMod (q j))) ∈ target := by
  classical
  dsimp only
  rw [root_residuePolynomial_iff (mul_pos hD ht)]
  apply exists_congr
  intro m
  have hfun :
      (fun j : Fin h => (tors j (fun i => m i % (D*t)) : ZMod (q j))) =
        (fun j : Fin h => (tors j m : ZMod (q j))) := by
    funext j
    apply (ZMod.intCast_eq_intCast_iff ..).mpr
    apply Int.ModEq.of_dvd (show (q j : ℤ) ∣ (t : ℤ) by exact_mod_cast hq j)
    exact cleared_mod_period hD (tors j) (S j) (hS j) (fun i => Nat.mod_modEq _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfun, hP, mul_eq_zero,
    Int.natCast_eq_zero, hD.ne', false_or, and_comm]

end EffectiveDML
