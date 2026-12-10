/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Ramification.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-! # Composition of local multiplicities and total ramification -/

@[expose] public section
noncomputable section
namespace EffectiveDML.Ramification
open Polynomial

private theorem fiber_ne_zero (f : ℂ[X]) (hf : 0 < f.natDegree) (z : ℂ) :
    f - C (f.eval z) ≠ 0 :=
  ne_zero_of_natDegree_gt (natDegree_sub_C (p := f) ▸ hf)

theorem localMultiplicity_pos (f : ℂ[X]) (hf : 0 < f.natDegree) (z : ℂ) :
    0 < localMultiplicity f z :=
  (rootMultiplicity_pos (fiber_ne_zero f hf z)).2 (by simp [IsRoot.def])

theorem localMultiplicity_le (f : ℂ[X]) (hf : 0 < f.natDegree) (z : ℂ) :
    localMultiplicity f z ≤ f.natDegree := by
  simpa [localMultiplicity, natDegree_pow, natDegree_sub_C] using
    natDegree_le_of_dvd (pow_rootMultiplicity_dvd (f - C (f.eval z)) z) (fiber_ne_zero f hf z)

private lemma rootMultiplicity_power (p : ℂ[X]) (hp : p ≠ 0) (z : ℂ) (n : ℕ) :
    (p ^ n).rootMultiplicity z = n * p.rootMultiplicity z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih,
      Nat.succ_mul]

/-- Factoring the outer fiber into a power of its linear factor times a unit at
the image point gives the chain rule. -/
theorem localMultiplicity_comp (f g : ℂ[X]) (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (z : ℂ) : localMultiplicity (f.comp g) z =
      localMultiplicity f (g.eval z) * localMultiplicity g z := by
  let u := f - C (f.eval (g.eval z))
  obtain ⟨q, hq, hn⟩ := u.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (fiber_ne_zero f hf (g.eval z)) (g.eval z)
  have he : ¬ (q.comp g).IsRoot z := by rwa [isRoot_comp, ← dvd_iff_isRoot]
  have hq0 : q.comp g ≠ 0 := fun h => he (by simp [h, IsRoot.def])
  have hcomp := congrArg (fun p : ℂ[X] => p.comp g) hq
  change (f - C (f.eval (g.eval z))).comp g = _ at hcomp
  simp only [sub_comp, C_comp, mul_comp, pow_comp, X_comp] at hcomp
  unfold localMultiplicity
  rw [eval_comp, hcomp, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (fiber_ne_zero g hg z)) hq0),
    rootMultiplicity_eq_zero he, add_zero, rootMultiplicity_power _ (fiber_ne_zero g hg z)]

/-- Iteration multiplies the local indices along the forward orbit of the input. -/
theorem localMultiplicity_polyIterate (f : ℂ[X]) (hf : 0 < f.natDegree) (n : ℕ) (z : ℂ) :
    localMultiplicity (polyIterate f n) z =
      ∏ j ∈ Finset.range n, localMultiplicity f (f.eval^[j] z) := by
  induction n generalizing z with
  | zero => simp [polyIterate, localMultiplicity, rootMultiplicity_X_sub_C_self]
  | succ n ih =>
    rw [polyIterate, localMultiplicity_comp _ f (by simpa using pow_pos hf n) hf, ih,
      Finset.prod_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

/-- At a totally ramified point the fiber polynomial is a scalar times a pure power. -/
theorem total_fiber_shape (f : ℂ[X]) (hf : 0 < f.natDegree) (z : ℂ)
    (h : localMultiplicity f z = f.natDegree) :
    ∃ k : ℂ, k ≠ 0 ∧ f = C k * (X - C z) ^ f.natDegree + C (f.eval z) := by
  have hd := pow_rootMultiplicity_dvd (f - C (f.eval z)) z
  change (X - C z) ^ localMultiplicity f z ∣ _ at hd
  rw [h] at hd
  obtain ⟨q, hq⟩ := hd
  have hq0 : q ≠ 0 := fun hq0 => fiber_ne_zero f hf z (by simpa [hq0] using hq)
  have hdeg := congrArg natDegree hq
  rw [natDegree_sub_C, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) hq0,
    natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
  have hc := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
  refine ⟨q.coeff 0, fun hzero => hq0 (by simpa [hzero] using hc), ?_⟩
  exact sub_eq_iff_eq_add.mp (by simpa only [mul_comm] using hq.trans (congrArg (_ * ·) hc))

private theorem eval_derivative_total (f : ℂ[X]) (z : ℂ) {k : ℂ}
    (h : f = C k * (X - C z) ^ f.natDegree + C (f.eval z)) (y : ℂ) :
    f.derivative.eval y = k * (f.natDegree * (y - z) ^ (f.natDegree - 1)) := by
  simpa [derivative_X_sub_C_pow, derivative_mul, eval_mul, eval_pow] using
    congrArg (fun p : ℂ[X] => p.derivative.eval y) h

/-- The only critical point of a totally ramified fiber's normal form is its center. -/
theorem totallyRamified_unique (f : ℂ[X]) (hd : 2 ≤ f.natDegree) {x y : ℂ}
    (hx : localMultiplicity f x = f.natDegree) (hy : localMultiplicity f y = f.natDegree) :
    x = y := by
  obtain ⟨k, hk, h⟩ := total_fiber_shape f (by omega) x hx
  obtain ⟨l, _, h'⟩ := total_fiber_shape f (by omega) y hy
  have hd' : f.natDegree - 1 ≠ 0 := by omega
  have hz : f.derivative.eval y = 0 := by simpa [hd'] using eval_derivative_total f y h' y
  rw [eval_derivative_total f x h y] at hz
  have hn : (f.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_contra hxy
  exact (mul_ne_zero hk (mul_ne_zero hn (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hxy))))) hz

/-- At a fixed totally ramified point, translate to the center and rescale by
a (degree minus one)-st root of the inverse leading scalar. -/
theorem affineConjugatePower_of_fixed_total (f : ℂ[X]) (hd : 2 ≤ f.natDegree) {z : ℂ}
    (ht : localMultiplicity f z = f.natDegree) (hz : f.eval z = z) :
    AffineConjugatePower f f.natDegree := by
  obtain ⟨k, hk, h⟩ := total_fiber_shape f (by omega) z ht
  rw [hz] at h
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq k⁻¹ (n := f.natDegree - 1) (by omega)
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [zero_pow (show f.natDegree - 1 ≠ 0 by omega)] at ha
    exact hk ha.symm
  have hka : k * a ^ f.natDegree = a := by
    conv_lhs => rw [show f.natDegree = (f.natDegree - 1) + 1 by omega, pow_succ, ha, ← mul_assoc,
      mul_inv_cancel₀ hk, one_mul]
  refine ⟨a, z, ha0, ?_⟩
  calc
    _ = (C k * (X - C z) ^ f.natDegree + C z).comp (C a * X + C z) :=
      congrArg (fun p : ℂ[X] => p.comp (C a * X + C z)) h
    _ = _ := by simp [add_comp, mul_comp, pow_comp, sub_comp, mul_pow, ← mul_assoc, ← map_pow,
                        ← map_mul, hka]

end EffectiveDML.Ramification
