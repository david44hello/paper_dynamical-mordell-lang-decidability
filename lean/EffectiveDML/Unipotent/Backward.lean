/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.BackwardNewton
public import EffectiveDML.Unipotent.Interpolation

/-! # Polynomial certificates for encoded unipotent hyperplane orbits

The two declarations here supply the backward representability and grid
soundness inputs to the finite-certificate search, for any number of generators.
-/

namespace EffectiveDML

open MvPolynomial

/-- A single positive integer clears the coefficients of the whole orbit
polynomial, uniformly over all natural time tuples. -/
public theorem validHit_exists_scaled_code {k : ℕ} (u : HitCode k) (hu : validHit u) :
    ∃ s : ℕ, 0 < s ∧ ∃ p : PolyCode k,
      ∀ n, evalCode p n = (s : ℤ) * orbitValue u n := by
  obtain ⟨P, _, he⟩ := exists_orbit_polynomial u hu
  obtain ⟨s, hs, p, hp⟩ := exists_scaled_code P
  refine ⟨s, hs, p, fun n ↦ ?_⟩
  exact_mod_cast (hp n).trans (congrArg ((s : ℚ) * ·) (he n))

/-- The grid in the encoded predicate suffices for equality at every time
tuple. The tested scale is arbitrary, including zero. -/
public theorem gridMatch_sound {k : ℕ} (p : PolyCode k) (u : HitCode k) (s : ℕ)
    (hu : validHit u) (hm : gridMatch p u s) :
    ∀ n, evalCode p n = (s : ℤ) * orbitValue u n := by
  obtain ⟨P, hd, he⟩ := exists_orbit_polynomial u hu
  have hpoly : codePolynomial p = C (s : ℚ) * P := by
    apply polynomial_eq_of_grid (w := gridWidth p u)
    · intro i
      exact (Nat.lt_succ_of_le (codePolynomial_degree p i)).trans_le (le_max_left ..)
    · intro i
      exact ((degreeOf_C_mul_le P i _).trans_lt (hd i)).trans_le (le_max_right ..)
    · intro t
      let n := fun i ↦ (t i).val
      change eval (fun i ↦ (n i : ℚ)) _ = eval (fun i ↦ (n i : ℚ)) _
      rw [codePolynomial_eval, map_mul, eval_C, he]
      exact_mod_cast hm t
  intro n
  have h := congrArg (eval (fun i ↦ (n i : ℚ))) hpoly
  rw [codePolynomial_eval, map_mul, eval_C, he] at h
  exact_mod_cast h

end EffectiveDML
