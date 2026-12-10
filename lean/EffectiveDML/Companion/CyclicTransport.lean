/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.Forward
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-! # Cyclic transport for Theorem 4.9(1)

Integer matrices act by group endomorphisms on powers of an abelian group.
Marking a point of infinite order preserves the exact zero set of a row.
On the split rational torus the marked point is the rational unit 2.
-/

@[expose] public section
namespace EffectiveDML.CyclicTransport

open scoped Matrix.Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {k : ℕ}

/-- The integer matrix acts by taking the integer linear combination in each row. -/
def matrixAction (G : Type*) [AddCommGroup G] :
    Matrix ι ι ℤ →* AddMonoid.End (ι → G) where
  toFun A := { toFun := (A • ·), map_zero' := smul_zero A, map_add' := smul_add A }
  map_one' := AddMonoidHom.ext fun v => one_smul _ v
  map_mul' A B := AddMonoidHom.ext fun v => mul_smul A B v

/-- The target subgroup on group-valued points is the kernel of this row map. -/
def rowMap (G : Type*) [AddCommGroup G] (w : ι → ℤ) : (ι → G) →+ G where
  toFun v := ∑ i, w i • v i
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

variable {G : Type*} [AddCommGroup G]

theorem marking_injective {P : G} (hP : ¬ IsOfFinAddOrder P) :
    Function.Injective (fun z : ℤ => z • P) :=
  injective_zsmul_iff_not_isOfFinAddOrder.mpr hP

omit [DecidableEq ι] in
theorem rowMap_mark (w v : ι → ℤ) (P : G) :
    rowMap G w (fun i => v i • P) = dotProduct w v • P := by
  change (∑ i, w i • (v i • P)) = (∑ i, w i * v i) • P
  simp only [Finset.sum_smul, mul_smul]

/-- Intertwining holds for every matrix on the entire marked lattice. -/
theorem matrixAction_mark (A : Matrix ι ι ℤ) (v : ι → ℤ) (P : G) :
    matrixAction G A (fun i => v i • P) = fun i => (A.mulVec v i) • P :=
  funext fun i => rowMap_mark (A i) v P

/-- The actual ordered orbit of the marked initial vector under the individual generators. -/
def markedOrbit (u : HitCode k) (P : G) (n : Fin k → ℕ) : Fin (dim u) → G :=
  ((List.ofFn fun i => matrixAction G (matrixAt u i) ^ n i).prod)
    (fun j => vectorAt u j • P)

/-- On a valid code the induced maps are commuting additive automorphisms
(units of the monoid of additive endomorphisms). -/
theorem generators_are_units_and_commute (G : Type*) [AddCommGroup G]
    (u : HitCode k) (hu : validHit u) :
    (∀ i, IsUnit (matrixAction G (matrixAt u i))) ∧
      ∀ i j, Commute (matrixAction G (matrixAt u i)) (matrixAction G (matrixAt u j)) := by
  refine ⟨fun i => ?_, fun i j => (hu.2.2 i j).map (matrixAction G)⟩
  have hnil : IsNilpotent (matrixAt u i - 1) := ⟨dim u, hu.2.1 i⟩
  have hunit : IsUnit (matrixAt u i) := by simpa using hnil.isUnit_add_one
  exact hunit.map (matrixAction G)

/-- The observed group point is exactly the integer orbit value times the marking. -/
theorem marked_value (u : HitCode k) (P : G) (n : Fin k → ℕ) :
    rowMap G (rowAt u) (markedOrbit u P n) = orbitValue u n • P := by
  let mats := List.ofFn fun i => matrixAt u i ^ n i
  have hprod : (List.ofFn fun i => matrixAction G (matrixAt u i) ^ n i).prod =
      matrixAction G mats.prod := by
    simp only [mats, map_list_prod, List.map_ofFn, Function.comp_def, map_pow]
  unfold markedOrbit
  rw [hprod, matrixAction_mark, rowMap_mark]
  rfl

theorem marked_mem_kernel {P : G} (hP : ¬ IsOfFinAddOrder P) (u : HitCode k) (n : Fin k → ℕ) :
    markedOrbit u P n ∈ (rowMap G (rowAt u)).ker ↔ orbitValue u n = 0 := by
  change rowMap G (rowAt u) (markedOrbit u P n) = 0 ↔ _
  rw [marked_value, ← zero_zsmul P, (marking_injective hP).eq_iff]

/-- The rational unit at which the torus orbit is marked. -/
def two : ℚˣ := Units.mk0 (2 : ℚ) (by decide)

/-- A torus generator in multiplicative coordinates is the monomial map of its matrix. -/
theorem torus_generator (A : Matrix ι ι ℤ) (z : ι → ℚˣ) (i : ι) :
    (matrixAction (Additive ℚˣ) A (fun j => Additive.ofMul (z j)) i).toMul =
      ∏ j, z j ^ A i j := by
  change (∑ j, A i j • Additive.ofMul (z j)).toMul = _
  rfl

/-- The split-torus character with the original integer row as its exponents. -/
def torusCharacter (w : ι → ℤ) : (ι → ℚˣ) →* ℚˣ where
  toFun z := ∏ j, z j ^ w j
  map_one' := by simp
  map_mul' x y := by simp [mul_zpow, Finset.prod_mul_distrib]

/-- Multiplicative coordinates of the orbit starting at `(2 ^ v_j)_j`. -/
def torusOrbit (u : HitCode k) (n : Fin k → ℕ) : Fin (dim u) → ℚˣ :=
  fun j => (markedOrbit u (Additive.ofMul two) n j).toMul

theorem torus_value (u : HitCode k) (n : Fin k → ℕ) :
    torusCharacter (rowAt u) (torusOrbit u n) = two ^ orbitValue u n := by
  exact congrArg Additive.toMul (marked_value u (Additive.ofMul two) n)

private theorem two_pow_injective : Function.Injective (fun z : ℤ => two ^ z) := by
  intro a b h
  apply zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1)
  simpa only [Units.val_zpow_eq_zpow_val, two, Units.val_mk0] using congrArg Units.val h

theorem torus_mem_kernel (u : HitCode k) (n : Fin k → ℕ) :
    torusOrbit u n ∈ (torusCharacter (rowAt u)).ker ↔ orbitValue u n = 0 := by
  change torusCharacter (rowAt u) (torusOrbit u n) = 1 ↔ _
  rw [torus_value, ← zpow_zero two, two_pow_injective.eq_iff]

private theorem rational_one_infinite : ¬ IsOfFinAddOrder (1 : ℚ) :=
  injective_zsmul_iff_not_isOfFinAddOrder.mp (by simpa using (Int.cast_injective (α := ℚ)))

/-- The same matrices, starting vector and nonzero row work simultaneously for
the rational additive group, the split rational torus and every marked abelian
group, including an elliptic curve's group of rational points. -/
theorem forward_all_families (p : PolyCode k) :
    ∃ u : HitCode k, validHit u ∧ ∀ n,
      orbitValue u n = evalCode p n ∧
      rowMap ℚ (rowAt u) (markedOrbit u (1 : ℚ) n) = (evalCode p n : ℚ) ∧
      (markedOrbit u (1 : ℚ) n ∈ (rowMap ℚ (rowAt u)).ker ↔ evalCode p n = 0) ∧
      torusCharacter (rowAt u) (torusOrbit u n) = two ^ evalCode p n ∧
      (torusOrbit u n ∈ (torusCharacter (rowAt u)).ker ↔ evalCode p n = 0) ∧
      ∀ (A : Type*) [AddCommGroup A] (P : A), ¬ IsOfFinAddOrder P →
        rowMap A (rowAt u) (markedOrbit u P n) = evalCode p n • P ∧
        (markedOrbit u P n ∈ (rowMap A (rowAt u)).ker ↔ evalCode p n = 0) := by
  obtain ⟨u, hu, he⟩ := forward_realizability p
  refine ⟨u, hu, fun n => ?_⟩
  rw [← he n]
  refine ⟨rfl, ?_, marked_mem_kernel rational_one_infinite u n, torus_value u n, torus_mem_kernel u n, fun A _ P hP =>
    ⟨marked_value u P n, marked_mem_kernel hP u n⟩⟩
  simp [marked_value]

/-- The quadratic example `y - x²` in the polynomial list encoding. -/
def parabolaCode : PolyCode 2 := [((1,0), ![0,1]), ((0,1), ![2,0])]

theorem eval_parabola (x y : ℕ) : evalCode parabolaCode ![x,y] = (y : ℤ) - (x : ℤ)^2 := by
  simp [evalCode, parabolaCode, signedVal, Fin.prod_univ_two, sub_eq_add_neg]

/-- One code realizes the square graph as the exact kernel return set in all
three families. The parameters are pairs as in `square_graph_not_semilinear`. -/
theorem parabola_returns :
    ∃ u : HitCode 2, validHit u ∧
      {xy : ℕ × ℕ | markedOrbit u (1 : ℚ) ![xy.1, xy.2] ∈ (rowMap ℚ (rowAt u)).ker} =
        {xy | xy.2 = xy.1 ^ 2} ∧
      {xy : ℕ × ℕ | torusOrbit u ![xy.1, xy.2] ∈ (torusCharacter (rowAt u)).ker} =
        {xy | xy.2 = xy.1 ^ 2} ∧
      ∀ (A : Type*) [AddCommGroup A] (P : A), ¬ IsOfFinAddOrder P →
        {xy : ℕ × ℕ | markedOrbit u P ![xy.1, xy.2] ∈ (rowMap A (rowAt u)).ker} =
          {xy | xy.2 = xy.1 ^ 2} := by
  obtain ⟨u, hu, he⟩ := forward_realizability parabolaCode
  have parabola (x y : ℕ) : orbitValue u ![x,y] = 0 ↔ y = x^2 := by
    rw [he, eval_parabola, sub_eq_zero]
    exact_mod_cast Iff.rfl
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · exact Set.ext fun xy => (marked_mem_kernel rational_one_infinite _ _).trans (parabola _ _)
  · exact Set.ext fun xy => (torus_mem_kernel _ _).trans (parabola _ _)
  · intro A _ P hP
    exact Set.ext fun xy => (marked_mem_kernel hP _ _).trans (parabola _ _)

end EffectiveDML.CyclicTransport
