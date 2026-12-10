/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.RationalNewton
public import EffectiveDML.Unipotent.Interpolation

/-! # Common-denominator orbit certificates and finite grid soundness -/

namespace EffectiveDML

open MvPolynomial

/-- Integer cross multiplication is exact at every tuple, including the zero tuple. -/
public theorem rational_cross_iff {k : ℕ} (u : RationalHitCode k) (n : Fin k → ℕ)
    (v : ℤ) (s : ℕ) :
    v * (rationalDen u : ℤ) ^ (∑ i, n i) = (s : ℤ) * orbitValue u.2 n ↔
      (v : ℚ) = (s : ℚ) * rationalOrbitValue u n := by
  have hq : (rationalDen u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero u.1)
  have he : (v : ℚ) * (rationalDen u : ℚ) ^ (∑ i, n i) = (s : ℚ) * (orbitValue u.2 n : ℚ) ↔
      (v : ℚ) = (s : ℚ) * rationalOrbitValue u n := by
    rw [← rationalOrbitValue_mul_den u n, ← mul_assoc]
    exact mul_left_inj' (pow_ne_zero _ hq)
  exact_mod_cast he

/-- A single positive scale clears the coefficients of the normalized orbit. -/
public theorem rationalValidHit_exists_scaled_code {k : ℕ} (u : RationalHitCode k)
    (hu : rationalValidHit u) :
    ∃ s : ℕ, 0 < s ∧ ∃ p : PolyCode k, ∀ n,
      evalCode p n * (rationalDen u : ℤ) ^ (∑ i, n i) = (s : ℤ) * orbitValue u.2 n := by
  obtain ⟨P, _, he⟩ := exists_rational_orbit_polynomial u hu
  obtain ⟨s, hs, p, hp⟩ := exists_scaled_code P
  exact ⟨s, hs, p, fun n ↦ (rational_cross_iff ..).mpr ((hp n).trans (congrArg ((s : ℚ) * ·) (he n)))⟩

/-- A rational grid match implies the cross-multiplied identity for all exponents. -/
public theorem rationalGridMatch_sound {k : ℕ} (p : PolyCode k) (u : RationalHitCode k) (s : ℕ)
    (hu : rationalValidHit u) (hm : rationalGridMatch p u s) :
    ∀ n, evalCode p n * (rationalDen u : ℤ) ^ (∑ i, n i) = (s : ℤ) * orbitValue u.2 n := by
  obtain ⟨P, hd, he⟩ := exists_rational_orbit_polynomial u hu
  have hpoly : codePolynomial p = C (s : ℚ) * P := by
    apply polynomial_eq_of_grid (w := gridWidth p u.2)
    · intro i
      exact (Nat.lt_succ_of_le (codePolynomial_degree p i)).trans_le (le_max_left ..)
    · intro i
      exact ((degreeOf_C_mul_le P i _).trans_lt (hd i)).trans_le (le_max_right ..)
    · intro t
      let n := fun i ↦ (t i).val
      change eval (fun i ↦ (n i : ℚ)) _ = eval (fun i ↦ (n i : ℚ)) _
      rw [codePolynomial_eval, map_mul, eval_C, he]
      exact (rational_cross_iff u n _ s).mp (hm t)
  intro n
  apply (rational_cross_iff ..).mpr
  have h := congrArg (eval (fun i ↦ (n i : ℚ))) hpoly
  rwa [codePolynomial_eval, map_mul, eval_C, he] at h

/-- Denominator one includes the entire signed integral model. -/
@[simp] public theorem rationalValidHit_integral {k : ℕ} (u : HitCode k) :
    rationalValidHit (0,u) ↔ validHit u := by simp [rationalValidHit, validHit, rationalDen]

@[simp] public theorem rationalGridMatch_integral {k : ℕ} (p : PolyCode k) (u : HitCode k) (s : ℕ) :
    rationalGridMatch p (0,u) s ↔ gridMatch p u s := by simp [rationalGridMatch, gridMatch, rationalDen]

@[simp] public theorem rationalUnipotentHit_integral {k : ℕ} (u : HitCode k) :
    rationalUnipotentHit (0,u) ↔ unipotentHit u := by simp [rationalUnipotentHit, unipotentHit]

/-- The original hitting predicate embeds primitively recursively by prefixing zero. -/
public theorem integral_reduces_rational (k : ℕ) : ManyOneReducible (@unipotentHit k) (@rationalUnipotentHit k) :=
  ⟨fun u ↦ (0,u), (Computable.const 0).pair Computable.id, fun u ↦ (rationalUnipotentHit_integral u).symm⟩

end EffectiveDML
