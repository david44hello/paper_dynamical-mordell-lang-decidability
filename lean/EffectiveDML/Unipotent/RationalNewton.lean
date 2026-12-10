/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.RationalDefs
public import EffectiveDML.Unipotent.BackwardNewton
import all EffectiveDML.Unipotent.BackwardNewton

/-! # Rational unipotent powers and their normalized orbit polynomial -/

namespace EffectiveDML

open Finset MvPolynomial

/-- The generator represented by an integer numerator and the common denominator. -/
@[expose] public noncomputable def rationalMatrixAt {k : ℕ} (u : RationalHitCode k) (i : Fin k) :
    Matrix (Fin (dim u.2)) (Fin (dim u.2)) ℚ :=
  (rationalDen u : ℚ)⁻¹ • (Int.castRingHom ℚ).mapMatrix (matrixAt u.2 i)

private theorem den_ne {k : ℕ} (u : RationalHitCode k) : (rationalDen u : ℚ) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero u.1)

private theorem rational_nilpotent {k : ℕ} {u : RationalHitCode k} (hu : rationalValidHit u)
    (i : Fin k) : (rationalMatrixAt u i - 1) ^ dim u.2 = 0 := by
  have h : rationalMatrixAt u i - 1 =
      (rationalDen u : ℚ)⁻¹ • (Int.castRingHom ℚ).mapMatrix
        (matrixAt u.2 i - (rationalDen u : Matrix _ _ ℤ)) := by
    rw [map_sub, smul_sub]
    congr 1
    ext a b
    by_cases h : a = b <;> simp [Matrix.one_apply, Matrix.smul_apply, Matrix.natCast_apply, h]
    exact (inv_mul_cancel₀ (den_ne u)).symm
  rw [h, smul_pow, ← map_pow, hu.2.1, map_zero, smul_zero]

/-- Evaluation using the decoded rational matrices and the integral row and point. -/
@[expose] public noncomputable def rationalOrbitValue {k : ℕ} (u : RationalHitCode k) (n : Fin k → ℕ) : ℚ :=
  dotProduct (fun r ↦ (rowAt u.2 r : ℚ)) (((List.ofFn fun i ↦ rationalMatrixAt u i ^ n i).prod).mulVec
    (fun r ↦ (vectorAt u.2 r : ℚ)))

/-- The rational evaluation is precisely the raw integer one divided by the
positive common denominator raised to the total number of generator steps. -/
public theorem rationalOrbitValue_mul_den {k : ℕ} (u : RationalHitCode k) (n : Fin k → ℕ) :
    rationalOrbitValue u n * (rationalDen u : ℚ)^(∑ i, n i) = (orbitValue u.2 n : ℚ) := by
  let q : ℚ := rationalDen u
  let A := rationalMatrixAt u
  let B := fun i ↦ (Int.castRingHom ℚ).mapMatrix (matrixAt u.2 i)
  have hgen (i : Fin k) : q • A i = B i := by
    change q • (q⁻¹ • B i) = _
    rw [smul_smul, mul_inv_cancel₀ (den_ne u), one_smul]
  have hlist (l : List (Fin k)) :
      q ^ (l.map n).sum • (l.map fun i ↦ A i ^ n i).prod = (l.map fun i ↦ B i ^ n i).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add,
        ← smul_mul_smul_comm, ih, ← smul_pow, hgen]
  have h := hlist (List.ofFn id)
  simp only [List.map_ofFn, Function.comp_id, List.sum_ofFn] at h
  let M := (List.ofFn fun i ↦ matrixAt u.2 i ^ n i).prod
  have hmap : (List.ofFn fun i ↦ B i ^ n i).prod = (Int.castRingHom ℚ).mapMatrix M := by
    simp only [M, map_list_prod, List.map_ofFn, Function.comp_def, map_pow, B]
  rw [hmap] at h
  unfold rationalOrbitValue
  rw [mul_comm]
  change q^(∑ i, n i) • dotProduct _ (((List.ofFn fun i ↦ A i ^ n i).prod).mulVec _) = _
  rw [← dotProduct_smul, ← Matrix.smul_mulVec, h]
  simp only [orbitValue, dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul]
  rfl

/-- A bounded Newton expansion over the rational matrix ring. -/
private theorem rational_newton {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ)
    (hn : (A-1)^d = 0) (m : ℕ) :
    A^m = ∑ j ∈ range d, m.choose j • (A-1)^j := by
  have h := (Commute.one_right (A-1)).add_pow m
  simp only [sub_add_cancel, one_pow, mul_one, ← nsmul_eq_mul'] at h
  rw [h]
  apply sum_congr_of_eq_on_inter
  · intro j _ hj
    rw [pow_eq_zero_of_le (Nat.le_of_not_gt (fun h ↦ hj (mem_range.mpr h))) hn, smul_zero]
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range, not_lt] at hj; omega), zero_smul]
  · intros; rfl

/-- Simultaneous polynomial representation of the normalized rational orbit.
The degree in each coordinate is strictly below the encoded dimension. -/
public theorem exists_rational_orbit_polynomial {k : ℕ} (u : RationalHitCode k)
    (hu : rationalValidHit u) :
    ∃ P : MvPolynomial (Fin k) ℚ, (∀ i, P.degreeOf i < dim u.2) ∧
      ∀ n : Fin k → ℕ, eval (fun i ↦ (n i : ℚ)) P = rationalOrbitValue u n := by
  let A := rationalMatrixAt u
  let G (i : Fin k) : Matrix (Fin (dim u.2)) (Fin (dim u.2)) (MvPolynomial (Fin k) ℚ) :=
    fun r c ↦ ∑ j ∈ range (dim u.2), C (((A i - 1)^j) r c) * choosePolynomial i j
  let M := (List.ofFn G).prod
  refine ⟨∑ r, C (rowAt u.2 r : ℚ) * ∑ c, M r c * C (vectorAt u.2 c : ℚ), ?_, ?_⟩
  · intro v
    have hg (i r c) : ((G i) r c).degreeOf v ≤ if v = i then dim u.2 - 1 else 0 := by
      apply (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
      intro j hj
      apply (degreeOf_C_mul_le ..).trans ((choosePolynomial_degree i v j).trans ?_)
      split_ifs <;> have := mem_range.mp hj <;> omega
    have hdeg := matrix_list_degree v G _ hg (List.ofFn id)
    simp only [List.map_ofFn, Function.comp_id, List.sum_ofFn, sum_ite_eq, mem_univ, ite_true] at hdeg
    apply lt_of_le_of_lt _ (show dim u.2 - 1 < dim u.2 by simp [dim])
    apply (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
    intro r _
    apply (degreeOf_C_mul_le ..).trans ((degreeOf_sum_le ..).trans (Finset.sup_le ?_))
    intro c _
    exact (degreeOf_mul_C_le ..).trans (hdeg r c)
  · intro n
    let e := eval (fun i ↦ (n i : ℚ))
    have hg (i) : e.mapMatrix (G i) = A i ^ n i := by
      rw [rational_newton _ (rational_nilpotent hu i)]
      ext r c
      change e (∑ j ∈ range (dim u.2), _) = _
      rw [Matrix.sum_apply]
      simp only [e, map_sum, map_mul, eval_C, choosePolynomial_eval]
      apply sum_congr rfl
      intro j _
      change _ = (n i).choose j • (((A i - 1)^j) r c)
      rw [nsmul_eq_mul, mul_comm]
    have hm : e.mapMatrix M = (List.ofFn fun i ↦ A i ^ n i).prod := by
      simp only [M, map_list_prod, List.map_ofFn, Function.comp_def, hg]
    simp only [map_sum, map_mul, eval_C, rationalOrbitValue, Matrix.mulVec, dotProduct]
    apply sum_congr rfl
    intro r _
    congr 1
    apply sum_congr rfl
    intro c _
    exact congrArg (· * (vectorAt u.2 c : ℚ)) (congrArg (fun T : Matrix _ _ ℚ ↦ T r c) hm)

end EffectiveDML
