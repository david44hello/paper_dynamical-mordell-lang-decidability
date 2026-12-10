/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Ramification.Local
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Lemma 5.5. Large iterated ramification forces affine monomial conjugacy -/

@[expose] public section
noncomputable section
namespace EffectiveDML.Ramification
open Polynomial

/-- Two successive totally ramified orbit points coincide, giving the fixed
center of an affine monomial conjugacy. -/
theorem affineConjugatePower_of_total_step (f : ℂ[X]) (hd : 2 ≤ f.natDegree) {z : ℂ}
    (hz : localMultiplicity f z = f.natDegree)
    (hz' : localMultiplicity f (f.eval z) = f.natDegree) : AffineConjugatePower f f.natDegree :=
  affineConjugatePower_of_fixed_total f hd hz (totallyRamified_unique f hd hz' hz)

/-- Without a fixed totally ramified point, every two-step block loses at least
one unit from its maximal possible local degree. -/
private theorem pair_bound (f : ℂ[X]) (hd : 2 ≤ f.natDegree) (h : ¬ AffineConjugatePower f f.natDegree)
    (z : ℂ) : localMultiplicity (polyIterate f 2) z ≤ f.natDegree ^ 2 - 1 := by
  have hp : 0 < f.natDegree := by omega
  have h₁ := localMultiplicity_le f hp z
  have h₂ := localMultiplicity_le f hp (f.eval z)
  have hu : localMultiplicity f (f.eval z) * localMultiplicity f z < f.natDegree * f.natDegree := by
    by_cases ht : localMultiplicity f z = f.natDegree
    · have ht' : localMultiplicity f (f.eval z) ≠ f.natDegree :=
        fun he => h (affineConjugatePower_of_total_step f hd ht he)
      rw [ht]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne h₂ ht') hp
    · exact (Nat.mul_le_mul_right _ h₂).trans_lt
        (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne h₁ ht) hp)
  simpa [polyIterate, localMultiplicity_comp f f hp hp, pow_two] using Nat.le_pred_of_lt hu

/-- Bound k disjoint pairs, allowing any number m of remaining steps. -/
private theorem block_bound (f : ℂ[X]) (hd : 2 ≤ f.natDegree) (h : ¬ AffineConjugatePower f f.natDegree)
    (m k : ℕ) (z : ℂ) : localMultiplicity (polyIterate f (m + 2 * k)) z ≤
      f.natDegree ^ m * (f.natDegree ^ 2 - 1) ^ k := by
  have hp : 0 < f.natDegree := by omega
  induction k generalizing z with
  | zero => simpa using localMultiplicity_le (polyIterate f m) (by simpa using pow_pos hp m) z
  | succ k ih =>
    rw [show m + 2 * (k + 1) = (m + 2 * k) + 2 by omega, polyIterate_add,
      localMultiplicity_comp _ _ (by simpa using pow_pos hp (m + 2 * k))
        (by simpa using pow_pos hp 2), pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul (ih _) (pair_bound f hd h z)

/-- Lemma 5.5, first assertion. The witnessing finite point may vary with n. -/
theorem ramification_criterion (f : ℂ[X]) (hd : 2 ≤ f.natDegree)
    (B : ℝ) (hB : 1 ≤ B)
    (h : ∀ N : ℕ, ∃ n > N, ∃ z : ℂ,
      (f.natDegree : ℝ) ^ n / B ≤ localMultiplicity (polyIterate f n) z) :
    AffineConjugatePower f f.natDegree := by
  by_contra hmono
  let d : ℝ := f.natDegree
  let s : ℝ := (f.natDegree ^ 2 - 1 : ℕ)
  have hp : 0 < d := by
    dsimp [d]
    exact_mod_cast (show 0 < f.natDegree by omega)
  have hB' : 0 < B := by linarith
  have hs : s < d ^ 2 := by
    change ((f.natDegree ^ 2 - 1 : ℕ) : ℝ) < (f.natDegree : ℝ) ^ 2
    exact_mod_cast Nat.sub_lt (pow_pos (by omega : 0 < f.natDegree) 2) Nat.zero_lt_one
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hB')
    (show s / d ^ 2 < 1 from (div_lt_one (pow_pos hp _)).mpr hs)
  rw [div_pow, div_lt_div_iff₀ (pow_pos (pow_pos hp _) _) hB', one_mul] at hk
  obtain ⟨n, hn, z, hz⟩ := h (2 * k)
  let m := n - 2 * k
  have hn' : n = m + 2 * k := by dsimp [m]; omega
  rw [hn'] at hz
  change d ^ (m + 2 * k) / B ≤ _ at hz
  have hu : (localMultiplicity (polyIterate f (m + 2 * k)) z : ℝ) ≤ d ^ m * s ^ k := by
    dsimp [d, s]
    exact_mod_cast block_bound f hd hmono m k z
  have hlow := (div_le_iff₀ hB').mp hz
  rw [pow_add, pow_mul] at hlow
  have hbad := hlow.trans (mul_le_mul_of_nonneg_right hu hB'.le)
  rw [mul_assoc] at hbad
  exact (mul_lt_mul_of_pos_left hk (pow_pos hp m)).not_ge hbad

private theorem total_point_of_conjugacy (F : ℂ[X]) {d : ℕ} (hd : 0 < d)
    (hF : 0 < F.natDegree) (h : AffineConjugatePower F d) : ∃ b, localMultiplicity F b = d := by
  obtain ⟨a, b, ha, he⟩ := h
  let L : ℂ[X] := C a * X + C b
  have hL : L.natDegree = 1 := by simp [L, natDegree_C_mul_X _ ha]
  have hLpos : 0 < L.natDegree := by omega
  have hLone (z : ℂ) : localMultiplicity L z = 1 := by
    have := localMultiplicity_le L hLpos z
    have := localMultiplicity_pos L hLpos z
    omega
  have hpower : localMultiplicity (X ^ d) (0 : ℂ) = d := by
    simpa [localMultiplicity, zero_pow hd.ne'] using rootMultiplicity_X_sub_C_pow (0 : ℂ) d
  have eq := congrArg (fun p : ℂ[X] => localMultiplicity p 0) he
  change localMultiplicity (F.comp L) 0 = localMultiplicity (L.comp (X ^ d)) 0 at eq
  rw [localMultiplicity_comp _ _ hF hLpos, localMultiplicity_comp _ _ hLpos (by simpa using hd),
    hLone, hLone, hpower, one_mul, mul_one] at eq
  exact ⟨b, by simpa [L] using eq⟩

/-- Lemma 5.5, iterate descent. A positive power-map iterate has full local
degree somewhere, incompatible with even one two-step loss. -/
theorem affineConjugatePower_of_iterate (f : ℂ[X]) (hd : 2 ≤ f.natDegree)
    (a : ℕ) (ha : 0 < a)
    (h : AffineConjugatePower (polyIterate f a) (f.natDegree ^ a)) :
    AffineConjugatePower f f.natDegree := by
  obtain _ | _ | m := a
  · omega
  · simpa [polyIterate] using h
  by_contra hmono
  have hp : 0 < f.natDegree := by omega
  obtain ⟨b, hb⟩ := total_point_of_conjugacy _ (pow_pos hp _) (by simpa using pow_pos hp _) h
  have hu := block_bound f hd hmono m 1 b
  simp only [mul_one, pow_one] at hu
  rw [hb, pow_add _ m 2] at hu
  have hs : f.natDegree ^ 2 - 1 < f.natDegree ^ 2 := Nat.sub_lt (pow_pos hp _) Nat.zero_lt_one
  exact (Nat.mul_lt_mul_of_pos_left hs (pow_pos hp m)).not_ge hu

end EffectiveDML.Ramification
