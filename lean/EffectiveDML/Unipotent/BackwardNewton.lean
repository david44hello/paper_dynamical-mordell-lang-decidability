/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin

/-! # Newton polynomials for matrix powers

A unipotent generator contributes one rational polynomial matrix. Only
its own variable occurs, to degree at most the nilpotence bound minus one.
We multiply these matrices in the order of the encoded orbit.
-/

namespace EffectiveDML

open Finset MvPolynomial

private noncomputable def choosePolynomial {k : ℕ} (i : Fin k) (j : ℕ) :
    MvPolynomial (Fin k) ℚ :=
  C ((j.factorial : ℚ)⁻¹) * ∑ h ∈ range (j+1),
    C ((descPochhammer ℚ j).coeff h) * X i ^ h

private theorem choosePolynomial_eval {k : ℕ} (i : Fin k) (j : ℕ) (n : Fin k → ℕ) :
    eval (fun i ↦ (n i : ℚ)) (choosePolynomial i j) = ((n i).choose j : ℚ) := by
  simp only [choosePolynomial, map_mul, map_sum, map_pow, eval_C, eval_X]
  rw [Nat.cast_choose_eq_descPochhammer_div ℚ, Polynomial.eval_eq_sum_range'
    (n := j+1) (by rw [descPochhammer_natDegree]; omega)]
  rw [div_eq_inv_mul]

private theorem choosePolynomial_degree {k : ℕ} (i v : Fin k) (j : ℕ) :
    (choosePolynomial i j).degreeOf v ≤ if v = i then j else 0 := by
  unfold choosePolynomial
  apply (degreeOf_C_mul_le ..).trans
  apply (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
  intro h hh
  apply (degreeOf_C_mul_le ..).trans
  split_ifs with hv
  · subst v; simpa using Nat.le_of_lt_succ (mem_range.mp hh)
  · simp [degreeOf_X_pow_of_ne h hv]

/-- The binomial theorem in the matrix ring terminates at the nilpotence
bound, independently of the exponent being evaluated. -/
private theorem matrix_newton {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : (A - 1)^d = 0) (m : ℕ) :
    A^m = ∑ j ∈ range d, m.choose j • (A-1)^j := by
  let N := A-1
  have hexp := (Commute.one_right N).add_pow m
  have hbin : A^m = ∑ j ∈ range (m+1), m.choose j • N^j := by
    simpa only [N, sub_add_cancel, one_pow, mul_one, nsmul_eq_mul'] using hexp
  rw [hbin]
  change (∑ j ∈ range (m+1), m.choose j • N^j) = ∑ j ∈ range d, m.choose j • N^j
  rcases le_total (m+1) d with h | h
  · apply sum_subset (range_mono h)
    intro j _ hj
    have hlt : m < j := by simp only [mem_range, not_lt] at hj; omega
    rw [Nat.choose_eq_zero_of_lt hlt, zero_smul]
  · symm
    apply sum_subset (range_mono h)
    intro j _ hj
    have hd : d ≤ j := Nat.le_of_not_gt (fun h ↦ hj (mem_range.mpr h))
    rw [pow_eq_zero_of_le hd hA, smul_zero]

private noncomputable def generatorPolynomial {k : ℕ} (u : HitCode k) (i : Fin k) :
    Matrix (Fin (dim u)) (Fin (dim u)) (MvPolynomial (Fin k) ℚ) :=
  fun r c ↦ ∑ j ∈ range (dim u),
    C ((((matrixAt u i - 1)^j) r c : ℤ) : ℚ) * choosePolynomial i j

private theorem generatorPolynomial_eval {k : ℕ} (u : HitCode k) (hu : validHit u)
    (i : Fin k) (n : Fin k → ℕ) :
    (eval (fun j ↦ (n j : ℚ))).mapMatrix (generatorPolynomial u i) =
      (Int.castRingHom ℚ).mapMatrix (matrixAt u i ^ n i) := by
  ext r c
  change eval _ (∑ j ∈ range (dim u), _) = (((matrixAt u i ^ n i) r c : ℤ) : ℚ)
  rw [matrix_newton _ (hu.2.1 i), Matrix.sum_apply]
  simp only [map_sum, map_mul, eval_C, choosePolynomial_eval, Matrix.smul_apply, nsmul_eq_mul,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  apply sum_congr rfl
  intro j _
  ring

private theorem generatorPolynomial_degree {k : ℕ} (u : HitCode k) (i v : Fin k)
    (r c : Fin (dim u)) :
    ((generatorPolynomial u i) r c).degreeOf v ≤ if v = i then dim u - 1 else 0 := by
  apply (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
  intro j hj
  apply (degreeOf_C_mul_le ..).trans ((choosePolynomial_degree i v j).trans ?_)
  split_ifs <;> have := mem_range.mp hj <;> omega

/-- Individual degree across a matrix product adds at most the bounds for
the individual factors. The inner matrix index only contributes a sum. -/
private theorem matrix_list_degree {k d : ℕ} (v : Fin k)
    (A : Fin k → Matrix (Fin d) (Fin d) (MvPolynomial (Fin k) ℚ))
    (b : Fin k → ℕ) (h : ∀ j r c, ((A j) r c).degreeOf v ≤ b j) (l : List (Fin k)) :
    ∀ r c, ((l.map A).prod r c).degreeOf v ≤ (l.map b).sum := by
  induction l with
  | nil =>
    intro r c
    simp only [List.map_nil, List.prod_nil, List.sum_nil, Matrix.one_apply]
    split_ifs <;> simp
  | cons j l ih =>
    intro r c
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Matrix.mul_apply]
    apply (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
    intro t _
    exact (degreeOf_mul_le ..).trans (Nat.add_le_add (h j r t) (ih t c))

private noncomputable def orbitPolynomial {k : ℕ} (u : HitCode k) : MvPolynomial (Fin k) ℚ :=
  let M := (List.ofFn (generatorPolynomial u)).prod
  ∑ r, C (rowAt u r : ℚ) * ∑ c, M r c * C (vectorAt u c : ℚ)

private theorem orbitPolynomial_degree {k : ℕ} (u : HitCode k) (v : Fin k) :
    (orbitPolynomial u).degreeOf v ≤ dim u - 1 := by
  have hmat := matrix_list_degree v (generatorPolynomial u)
    (fun j ↦ if v = j then dim u - 1 else 0) (fun j ↦ generatorPolynomial_degree u j v)
    (List.ofFn id)
  simp only [List.map_ofFn, Function.comp_id, List.sum_ofFn,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hmat
  apply (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
  intro r _
  apply (degreeOf_C_mul_le ..).trans
  apply (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
  intro c _
  exact (degreeOf_mul_C_le ..).trans (hmat r c)

private theorem orbitPolynomial_eval {k : ℕ} (u : HitCode k) (hu : validHit u) (n : Fin k → ℕ) :
    eval (fun i ↦ (n i : ℚ)) (orbitPolynomial u) = (orbitValue u n : ℚ) := by
  let e := eval (fun i ↦ (n i : ℚ))
  have hmat : e.mapMatrix (List.ofFn (generatorPolynomial u)).prod =
      (Int.castRingHom ℚ).mapMatrix (List.ofFn fun i ↦ matrixAt u i ^ n i).prod := by
    rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 2
    funext i
    exact generatorPolynomial_eval u hu i n
  have hentry (r c) := congrArg (fun M : Matrix (Fin (dim u)) (Fin (dim u)) ℚ ↦ M r c) hmat
  unfold orbitPolynomial orbitValue
  simp only [map_sum, map_mul, eval_C, dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul]
  apply sum_congr rfl
  intro r _
  congr 1
  apply sum_congr rfl
  intro c _
  rw [show eval _ ((List.ofFn (generatorPolynomial u)).prod r c) = _ from hentry r c]
  rfl

/-- The actual matrix orbit, as a rational polynomial of individual degree
at most `dim u - 1` in each time coordinate. -/
public theorem exists_orbit_polynomial {k : ℕ} (u : HitCode k) (hu : validHit u) :
    ∃ P : MvPolynomial (Fin k) ℚ, (∀ i, P.degreeOf i < dim u) ∧
      ∀ n : Fin k → ℕ, eval (fun i ↦ (n i : ℚ)) P = (orbitValue u n : ℚ) := by
  refine ⟨orbitPolynomial u, fun i ↦ (orbitPolynomial_degree u i).trans_lt ?_, orbitPolynomial_eval u hu⟩
  simp [dim]

end EffectiveDML
