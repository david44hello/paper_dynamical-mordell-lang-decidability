/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.Defs
public import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Rat.Cast.Lemmas

/-! # Finite polynomial codes and interpolation on the natural-number grid -/

namespace EffectiveDML

open Finset MvPolynomial

private theorem foldMax_bounds (l : List ℕ) (b : ℕ) :
    b ≤ l.foldl max b ∧ ∀ x ∈ l, x ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hb, hl⟩ := ih (max b a)
    exact ⟨(le_max_left ..).trans hb, fun x hx ↦
      (List.mem_cons.mp hx).elim (fun he ↦ he.le.trans ((le_max_right ..).trans hb)) (hl x)⟩

private theorem exponent_le_coordDegree {k : ℕ} {p : PolyCode k}
    {t : Signed × (Fin k → ℕ)} (ht : t ∈ p) (i : Fin k) : t.2 i ≤ coordDegree p := by
  apply ((foldMax_bounds (List.ofFn t.2) 0).2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).trans
  exact (foldMax_bounds _ 0).2 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

/-- Interpret a list of signed monomials over the rationals. -/
public noncomputable def codePolynomial {k : ℕ} (p : PolyCode k) : MvPolynomial (Fin k) ℚ :=
  (p.map fun t ↦ monomial (Finsupp.equivFunOnFinite.symm t.2) (signedVal t.1 : ℚ)).sum

public theorem codePolynomial_eval {k : ℕ} (p : PolyCode k) (n : Fin k → ℕ) :
    eval (fun i ↦ (n i : ℚ)) (codePolynomial p) = (evalCode p n : ℚ) := by
  induction p with
  | nil => simp [codePolynomial, evalCode]
  | cons t l ih =>
    simp only [codePolynomial, evalCode, List.map_cons, List.sum_cons, map_add, Int.cast_add,
      Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast, eval_monomial, Finsupp.prod_pow,
      Finsupp.coe_equivFunOnFinite_symm] at ih ⊢
    rw [ih]

public theorem codePolynomial_degree {k : ℕ} (p : PolyCode k) (i : Fin k) :
    (codePolynomial p).degreeOf i ≤ coordDegree p := by
  suffices ∀ l : PolyCode k, (∀ t ∈ l, t.2 i ≤ coordDegree p) →
      (codePolynomial l).degreeOf i ≤ coordDegree p from
    this p fun _ ht ↦ exponent_le_coordDegree ht i
  intro l
  induction l with
  | nil => simp [codePolynomial]
  | cons t l ih =>
    intro h
    change degreeOf i (monomial _ _ + codePolynomial l) ≤ _
    apply (degreeOf_add_le ..).trans (max_le _ _)
    · by_cases hz : (signedVal t.1 : ℚ) = 0
      · simp [hz]
      · rw [degreeOf_monomial_eq _ _ hz]
        exact h t List.mem_cons_self
    · exact ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- Equality on a width-`w` grid determines rational polynomials of individual
degree strictly below `w`, including polynomials in zero variables. -/
public theorem polynomial_eq_of_grid {k w : ℕ} (P Q : MvPolynomial (Fin k) ℚ)
    (hp : ∀ i, P.degreeOf i < w) (hq : ∀ i, Q.degreeOf i < w)
    (h : ∀ t : Fin k → Fin w, eval (fun i ↦ ((t i).val : ℚ)) P =
      eval (fun i ↦ ((t i).val : ℚ)) Q) : P = Q := by
  classical
  let e : Fin w ↪ ℚ := ⟨fun j ↦ (j.val : ℚ), fun i j hij ↦ Fin.ext (Nat.cast_injective (R := ℚ) hij)⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ univ.map e)
  · intro i
    simpa using (degreeOf_sub_le i P Q).trans_lt (max_lt (hp i) (hq i))
  · intro x hx
    choose t _ ht using fun i ↦ mem_map.mp (hx i)
    have he : (fun i ↦ ((t i).val : ℚ)) = x := funext ht
    rw [map_sub, ← he, h t, sub_self]

/-- Clear all denominators in the finite support of a rational polynomial and
write its signed integer coefficients and exponent vectors as an actual code. -/
public theorem exists_scaled_code {k : ℕ} (P : MvPolynomial (Fin k) ℚ) :
    ∃ s : ℕ, 0 < s ∧ ∃ p : PolyCode k, ∀ n : Fin k → ℕ,
      (evalCode p n : ℚ) = (s : ℚ) * eval (fun i ↦ (n i : ℚ)) P := by
  classical
  let s := ∏ m ∈ P.support, (P.coeff m).den
  have hs : 0 < s := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ Rat.den_nz _)
  have hd (m) (hm : m ∈ P.support) : (P.coeff m).den ∣ s := Finset.dvd_prod_of_mem _ hm
  let z := fun m ↦ ((s / (P.coeff m).den : ℕ) : ℤ) * (P.coeff m).num
  have hz (m) (hm : m ∈ P.support) : (z m : ℚ) = (s : ℚ) * P.coeff m := by
    obtain ⟨b, hb⟩ := hd m hm
    have hpos := (P.coeff m).den_pos
    have hbq : s / (P.coeff m).den = b := by rw [hb, Nat.mul_div_cancel_left _ hpos]
    simp only [z, hbq, Int.cast_mul, Int.cast_natCast]
    have hn := (div_eq_iff (by exact_mod_cast hpos.ne' : ((P.coeff m).den : ℚ) ≠ 0)).mp
      (P.coeff m).num_div_den
    rw [hn, hb, Nat.cast_mul]; ring
  let term := fun m : Fin k →₀ ℕ ↦ (((z m).toNat, (-(z m)).toNat), (m : Fin k → ℕ))
  refine ⟨s, hs, P.support.toList.map term, ?_⟩
  intro n
  have ht (m) : signedVal (term m).1 = z m := by dsimp [term, signedVal]; omega
  simp only [evalCode, List.map_map, Function.comp_def, ht, Finset.sum_map_toList, Int.cast_sum,
    Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast, eval_eq', Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [hz m hm, mul_assoc]

end EffectiveDML
