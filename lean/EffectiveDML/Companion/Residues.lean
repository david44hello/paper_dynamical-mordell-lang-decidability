/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Positivity

/-! # Eliminating periodic torsion conditions without introducing variables -/

@[expose] public section
noncomputable section

namespace EffectiveDML
open MvPolynomial

/-- Congruent coordinates give congruent values of an integer polynomial. -/
theorem eval_modEq {k : ℕ} (P : MvPolynomial (Fin k) ℤ) {x y : Fin k → ℤ} {q : ℤ}
    (h : ∀ i, x i ≡ y i [ZMOD q]) : eval x P ≡ eval y P [ZMOD q] := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simpa only [map_add] using hp.add hr
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.mul (h i)

/-- If D clears the denominator of an integer-valued polynomial function,
its reduction modulo t is periodic modulo D*t in each exponent. -/
theorem cleared_mod_period {k D t : ℕ} (hD : 0 < D) (f : (Fin k → ℕ) → ℤ)
    (P : MvPolynomial (Fin k) ℤ)
    (hP : ∀ m, eval (fun i => (m i : ℤ)) P = (D : ℤ) * f m)
    {m n : Fin k → ℕ} (hn : ∀ i, m i ≡ n i [MOD D*t]) :
    f m ≡ f n [ZMOD (t : ℤ)] := by
  have H := eval_modEq P (fun i => Int.natCast_modEq_iff.mpr (hn i))
  rw [hP, hP, Nat.cast_mul] at H
  exact Int.ModEq.mul_left_cancel' (by exact_mod_cast hD.ne') H

/-- Combine a system of free-coordinate polynomials by sum of squares and a
finite set of allowable torsion residues by a product of affine substitutions. -/
def residuePolynomial {k r L : ℕ} (P : Fin r → MvPolynomial (Fin k) ℤ)
    (good : Finset (Fin k → Fin L)) : MvPolynomial (Fin k) ℤ :=
  ∏ s ∈ good, bind₁ (fun i => C ((s i).val : ℤ) + C (L : ℤ) * X i) (∑ j, P j ^ 2)

private theorem eval_residueFactor {k r L : ℕ} (P : Fin r → MvPolynomial (Fin k) ℤ)
    (s : Fin k → Fin L) (n : Fin k → ℕ) :
    eval (fun i => (n i : ℤ))
      (bind₁ (fun i => C ((s i).val : ℤ) + C (L : ℤ) * X i) (∑ j, P j ^ 2)) =
      ∑ j, (eval (fun i => (((s i).val + L * n i : ℕ) : ℤ)) (P j)) ^ 2 := by
  change eval₂Hom (RingHom.id ℤ) _ _ = _
  rw [eval₂Hom_bind₁]
  simp only [map_sum, map_pow, map_add, map_mul, coe_eval₂Hom, eval₂_C, eval₂_X,
    RingHom.id_apply, Nat.cast_add, Nat.cast_mul]
  rfl

/-- The output has exactly k variables, including when there are no good
residues or no free coordinates. -/
theorem root_residuePolynomial_iff {k r L : ℕ} (hL : 0 < L)
    (P : Fin r → MvPolynomial (Fin k) ℤ) (good : Finset (Fin k → Fin L)) :
    (∃ n : Fin k → ℕ, eval (fun i => (n i : ℤ)) (residuePolynomial P good) = 0) ↔
    ∃ m : Fin k → ℕ, (fun i => (⟨m i % L, Nat.mod_lt _ hL⟩ : Fin L)) ∈ good ∧
      ∀ j, eval (fun i => (m i : ℤ)) (P j) = 0 := by
  classical
  have hits (n : Fin k → ℕ) :
      eval (fun i => (n i : ℤ)) (residuePolynomial P good) = 0 ↔
      ∃ s ∈ good, ∀ j, eval (fun i => (((s i).val + L*n i : ℕ) : ℤ)) (P j) = 0 := by
    simp only [residuePolynomial, map_prod, Finset.prod_eq_zero_iff, eval_residueFactor]
    apply exists_congr
    intro s
    apply and_congr_right
    intro _
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨s,hs,he⟩ := (hits n).mp hn
    refine ⟨fun i => (s i).val + L*n i, ?_, he⟩
    convert hs using 1
    ext i
    simp [Nat.mod_eq_of_lt (s i).isLt]
  · rintro ⟨m,hm,he⟩
    refine ⟨fun i => m i / L, (hits _).mpr ⟨_,hm,?_⟩⟩
    intro j
    simpa only [Nat.mod_add_div] using he j

end EffectiveDML
