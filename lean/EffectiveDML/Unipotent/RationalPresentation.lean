/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.RationalNewton
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.List.GetD

/-! # Common-denominator presentations of finite rational matrix families

Matrix entries have one common denominator. Independently clearing the
denominators of the point and row multiplies all hyperplane evaluations by
a fixed positive scalar, preserving the exponent tuples that hit.
-/

namespace EffectiveDML

private theorem clearFinite {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∃ z : ι → ℤ, ∀ i, (z i : ℚ) = (q : ℚ) * f i := by
  classical
  let q := ∏ i, (f i).den
  refine ⟨q, Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (f i).den_nz),
    fun i ↦ ((q / (f i).den : ℕ) : ℤ) * (f i).num, ?_⟩
  intro i
  obtain ⟨b, hb⟩ : (f i).den ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hq : q / (f i).den = b := by rw [hb, Nat.mul_div_cancel_left _ (f i).den_pos]
  simp only [hq, Int.cast_mul, Int.cast_natCast]
  rw [(div_eq_iff (by exact_mod_cast (f i).den_nz : ((f i).den : ℚ) ≠ 0)).mp (f i).num_div_den,
    hb, Nat.cast_mul]; ring

private def signed (z : ℤ) : Signed := (z.toNat, (-z).toNat)
private theorem signed_eq (z : ℤ) : signedVal (signed z) = z := by unfold signed signedVal; omega

private theorem getD_ofFn {α : Type*} {d : ℕ} (f : Fin d → α) (i : Fin d) (a : α) :
    (List.ofFn f).getD i.val a = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem nilpotent_pow_dim {d : ℕ} (N : Matrix (Fin d) (Fin d) ℚ) (h : IsNilpotent N) :
    N ^ d = 0 := by
  have he := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (N.isNilpotent_charpoly_sub_pow_of_isNilpotent h))
  have hc := N.aeval_self_charpoly
  simpa [he] using hc

/-- The integer validity test expresses unipotence and commutation of the
*normalized* matrices. The numerator matrices need only commute and have
nilpotent displacement from the scalar matrix `qI`. -/
public theorem rationalValidHit_iff_normalized {k : ℕ} (u : RationalHitCode k) :
    rationalValidHit u ↔ rowAt u.2 ≠ 0 ∧
      (∀ i, (rationalMatrixAt u i - 1)^dim u.2 = 0) ∧
      ∀ i j, Commute (rationalMatrixAt u i) (rationalMatrixAt u j) := by
  let q : ℚ := rationalDen u
  let f : Matrix (Fin (dim u.2)) (Fin (dim u.2)) ℤ →+*
      Matrix (Fin (dim u.2)) (Fin (dim u.2)) ℚ := (Int.castRingHom ℚ).mapMatrix
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero u.1)
  have hf : Function.Injective f := by
    intro B D h
    ext i j
    exact Int.cast_injective (α := ℚ) (congrArg (fun M : Matrix _ _ ℚ ↦ M i j) h)
  have hm (i) : f (matrixAt u.2 i) = q • rationalMatrixAt u i := by
    change f (matrixAt u.2 i) = q • (q⁻¹ • f (matrixAt u.2 i))
    rw [smul_smul, mul_inv_cancel₀ hq, one_smul]
  have hI : (↑(rationalDen u) : Matrix (Fin (dim u.2)) (Fin (dim u.2)) ℚ) = q • 1 := by
    change _ = (rationalDen u : ℚ) • (1 : Matrix (Fin (dim u.2)) (Fin (dim u.2)) ℚ)
    rw [Nat.cast_smul_eq_nsmul ℚ, Nat.smul_one_eq_cast]
  unfold rationalValidHit
  apply and_congr Iff.rfl
  apply and_congr
  · apply forall_congr'
    intro i
    rw [← hf.eq_iff, map_pow, map_sub, hm, map_natCast, hI, ← smul_sub, smul_pow, map_zero]
    simp [hq]
  · apply forall_congr'; intro i
    apply forall_congr'; intro j
    change matrixAt u.2 i * matrixAt u.2 j = _ ↔ rationalMatrixAt u i * rationalMatrixAt u j = _
    rw [← hf.eq_iff, map_mul, map_mul, hm, hm, smul_mul_smul_comm, smul_mul_smul_comm]
    exact (smul_right_injective _ (mul_ne_zero hq hq)).eq_iff

/-- A hit is exactly a zero of the normalized rational hyperplane orbit. -/
public theorem rationalUnipotentHit_iff_normalized {k : ℕ} (u : RationalHitCode k) :
    rationalUnipotentHit u ↔
      (rowAt u.2 ≠ 0 ∧ (∀ i, (rationalMatrixAt u i - 1)^dim u.2 = 0) ∧
        ∀ i j, Commute (rationalMatrixAt u i) (rationalMatrixAt u j)) ∧
      ∃ n, rationalOrbitValue u n = 0 := by
  refine and_congr (rationalValidHit_iff_normalized u) (exists_congr fun n ↦ ?_)
  have hq : (rationalDen u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero u.1)
  have h : (orbitValue u.2 n : ℚ) = 0 ↔ rationalOrbitValue u n = 0 := by
    rw [← rationalOrbitValue_mul_den u n]
    simp [hq]
  exact_mod_cast h

/-- Every finite family of rational matrices in positive dimension, with an
arbitrary rational point and row, admits an exact common-denominator presentation.
The two vector scales are positive and independent of time. -/
public theorem rational_family_representable {k d : ℕ}
    (A : Fin k → Matrix (Fin (d+1)) (Fin (d+1)) ℚ) (x y : Fin (d+1) → ℚ) :
    ∃ (q₀ : ℕ) (generators : Fin k → MatCode) (point row : List Signed) (a b : ℕ),
      let u : RationalHitCode k := (q₀, d, generators, point, row)
      0 < a ∧ 0 < b ∧ (∀ i, rationalMatrixAt u i = A i) ∧
      (∀ r, (vectorAt u.2 r : ℚ) = (a : ℚ) * x r) ∧
      (∀ r, (rowAt u.2 r : ℚ) = (b : ℚ) * y r) ∧
      (rationalValidHit u ↔ y ≠ 0 ∧ (∀ i, IsNilpotent (A i - 1)) ∧ ∀ i j, Commute (A i) (A j)) ∧
      ∀ n : Fin k → ℕ, orbitValue u.2 n = 0 ↔
        dotProduct y ((List.ofFn fun i ↦ A i ^ n i).prod.mulVec x) = 0 := by
  classical
  obtain ⟨q, hq, M, hM⟩ := clearFinite (fun z : Fin k × Fin (d+1) × Fin (d+1) ↦ A z.1 z.2.1 z.2.2)
  obtain ⟨a, ha, X, hX⟩ := clearFinite x
  obtain ⟨b, hb, Y, hY⟩ := clearFinite y
  obtain ⟨q₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let B := fun i : Fin k ↦ List.ofFn (fun r : Fin (d+1) ↦ List.ofFn (fun c : Fin (d+1) ↦ signed (M (i,r,c))))
  let u : RationalHitCode k := (q₀, d, B, List.ofFn (signed ∘ X), List.ofFn (signed ∘ Y))
  refine ⟨q₀, B, List.ofFn (signed ∘ X), List.ofFn (signed ∘ Y), a, b, ha, hb, ?_⟩
  change (∀ i, rationalMatrixAt u i = A i) ∧ _
  let q : ℚ := q₀.succ
  have hq' : q ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let castM : Matrix (Fin (d+1)) (Fin (d+1)) ℤ →+* Matrix (Fin (d+1)) (Fin (d+1)) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have hmat (i : Fin k) : castM (matrixAt u.2 i) = q • A i := by
    ext r c
    change ((signedVal (((B i).getD r.val []).getD c.val (0,0)) : ℤ) : ℚ) = q * A i r c
    simpa only [B, getD_ofFn, signed_eq] using hM (i,r,c)
  have hx (r : Fin (d+1)) : (vectorAt u.2 r : ℚ) = (a : ℚ) * x r := by
    simpa only [vectorAt, u, getD_ofFn, Function.comp_apply, signed_eq] using hX r
  have hy' (r : Fin (d+1)) : (rowAt u.2 r : ℚ) = (b : ℚ) * y r := by
    simpa only [rowAt, u, getD_ofFn, Function.comp_apply, signed_eq] using hY r
  have hgen (i) : rationalMatrixAt u i = A i := by
    change q⁻¹ • castM (matrixAt u.2 i) = A i
    rw [hmat, smul_smul, inv_mul_cancel₀ hq', one_smul]
  refine ⟨hgen, hx, hy', ?_, ?_⟩
  · change rationalValidHit u ↔ _
    rw [rationalValidHit_iff_normalized]
    simp_rw [hgen]
    apply and_congr
    · apply not_congr
      constructor
      · intro he
        ext r
        have hh := hy' r
        rw [he] at hh
        change (0 : ℚ) = (b : ℚ) * y r at hh
        exact (mul_eq_zero.mp hh.symm).resolve_left (Nat.cast_ne_zero.mpr hb.ne')
      · intro he
        ext r
        have hh := hy' r
        rw [he] at hh
        change (rowAt u.2 r : ℚ) = (b : ℚ) * 0 at hh
        rw [mul_zero] at hh
        exact_mod_cast hh
    · refine and_congr ?_ Iff.rfl
      apply forall_congr'
      intro i
      exact ⟨fun h ↦ ⟨_, h⟩, nilpotent_pow_dim _⟩
  · intro n
    let T := (List.ofFn fun i ↦ A i ^ n i).prod
    have hv : rationalOrbitValue u n = (b : ℚ) * ((a : ℚ) * dotProduct y (T.mulVec x)) := by
      let U : Fin k → Matrix (Fin (d+1)) (Fin (d+1)) ℚ := rationalMatrixAt u
      let py : Fin (d+1) → ℚ := fun r ↦ (rowAt u.2 r : ℚ)
      let px : Fin (d+1) → ℚ := fun r ↦ (vectorAt u.2 r : ℚ)
      change dotProduct py ((List.ofFn fun i ↦ U i ^ n i).prod.mulVec px) = _
      rw [show U = A from funext hgen, show py = (b : ℚ) • y from funext hy',
        show px = (a : ℚ) • x from funext hx]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]; rfl
    have h := rationalOrbitValue_mul_den u n
    rw [hv] at h
    have hz : (orbitValue u.2 n : ℚ) = 0 ↔ dotProduct y (T.mulVec x) = 0 := by
      rw [← h]
      simp [(Nat.cast_ne_zero.mpr hb.ne' : (b : ℚ) ≠ 0),
        (Nat.cast_ne_zero.mpr ha.ne' : (a : ℚ) ≠ 0), show (rationalDen u : ℚ) ≠ 0 from hq']
    exact_mod_cast hz

end EffectiveDML
