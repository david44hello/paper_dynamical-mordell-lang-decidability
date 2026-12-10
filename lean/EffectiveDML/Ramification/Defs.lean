/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Basic.Complex.Basic

/-! # Local ramification and affine conjugacy for complex polynomials -/

@[expose] public section
noncomputable section

namespace EffectiveDML.Ramification
open Polynomial

/-- Compositional iteration, starting at the identity polynomial. -/
def polyIterate (f : ℂ[X]) : ℕ → ℂ[X]
  | 0 => X
  | n + 1 => (polyIterate f n).comp f

/-- Order of vanishing of the fiber polynomial at the chosen point. -/
def localMultiplicity (f : ℂ[X]) (z : ℂ) : ℕ :=
  (f - C (f.eval z)).rootMultiplicity z

/-- An invertible affine change of coordinates intertwines the power map and f. -/
def AffineConjugatePower (f : ℂ[X]) (d : ℕ) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ f.comp (C a * X + C b) = (C a * X + C b).comp (X ^ d)

@[simp] theorem natDegree_polyIterate (f : ℂ[X]) (n : ℕ) :
    (polyIterate f n).natDegree = f.natDegree ^ n := by
  induction n with
  | zero => simp [polyIterate]
  | succ n ih => simp [polyIterate, natDegree_comp, ih, pow_succ]

@[simp] theorem eval_polyIterate (f : ℂ[X]) (n : ℕ) (z : ℂ) :
    (polyIterate f n).eval z = f.eval^[n] z := by
  induction n generalizing z with
  | zero => simp [polyIterate]
  | succ n ih => simp [polyIterate, eval_comp, ih, Function.iterate_succ_apply]

theorem polyIterate_add (f : ℂ[X]) (n m : ℕ) :
    polyIterate f (n + m) = (polyIterate f n).comp (polyIterate f m) := by
  induction m with
  | zero => simp [polyIterate]
  | succ m ih => simp [polyIterate, ih, comp_assoc]

end EffectiveDML.Ramification
