/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.LinearAlgebra.Countable

/-! # Minkowski's hypercube bound for the determinant of a real Gram matrix -/

@[expose] public section
noncomputable section

namespace EffectiveDML.Lattice

open Matrix MeasureTheory Set
open scoped MatrixOrder

/-- Pull an open cube back through U and apply Minkowski to the standard integer
lattice. Its half-open unit fundamental domain has volume one. -/
private theorem exists_integer_in_cube {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (hU : U.det ≠ 0) {r : ℝ} (hr : 0 < r) (hvol : |U.det| < r ^ d) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧ ∀ i, |(U *ᵥ fun j => (z j : ℝ)) i| < r := by
  classical
  let b := Pi.basisFun ℝ (Fin d)
  let L := Submodule.span ℤ (Set.range b)
  let cube := Set.pi Set.univ (fun _ : Fin d => Set.Ioo (-r) r)
  let T := Matrix.toLin' U
  have hT : LinearMap.det T = U.det := LinearMap.det_toLin' U
  have hf : volume (ZSpan.fundamentalDomain b) = 1 := by
    simp [b, ZSpan.fundamentalDomain_pi_basisFun, volume_pi_pi, Real.volume_Ico]
  have hc : volume cube = ENNReal.ofReal ((2*r)^d) := by
    simp [cube, volume_pi_pi, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      ENNReal.ofReal_pow (by positivity : 0 ≤ 2*r)]
  have hbig : (2 : ℝ)^d < |U.det⁻¹| * (2*r)^d := by
    rw [abs_inv, mul_pow, mul_left_comm, ← div_eq_inv_mul]
    calc
      (2 : ℝ)^d = 2^d * 1 := (mul_one _).symm
      _ < _ := mul_lt_mul_of_pos_left ((one_lt_div (abs_pos.mpr hU)).mpr hvol) (by positivity)
  have hv : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin d → ℝ) <
      volume (T ⁻¹' cube) := by
    rw [hf, one_mul, Module.finrank_pi, Fintype.card_fin,
      volume.addHaar_preimage_linearMap (hT.trans_ne hU), hT, hc,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    simpa only [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : 0 ≤ (2:ℝ)^d)).mpr hbig
  have hs : ∀ x ∈ T ⁻¹' cube, -x ∈ T ⁻¹' cube := by
    intro x hx
    change T (-x) ∈ cube
    rw [map_neg]
    intro i hi
    have hxi := hx (i := i) hi
    exact ⟨by simpa using neg_lt_neg hxi.2, by simpa using neg_lt_neg hxi.1⟩
  have hconv : Convex ℝ (T ⁻¹' cube) := (convex_pi fun _ _ => convex_Ioo _ _).linear_preimage T
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx, hxc⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs hconv hv
  have hint (i : Fin d) : ∃ n : ℤ, (n : ℝ) = x.val i :=
    ((Pi.basisFun ℝ (Fin d)).mem_span_iff_repr_mem ℤ x.val).mp x.property i
  choose z hz using hint
  have he : (fun j => (z j : ℝ)) = x.val := funext hz
  refine ⟨z, ?_, fun i => ?_⟩
  · intro hz0
    apply hx
    apply Subtype.ext
    change x.val = fun _ => 0
    rw [← he, hz0]
    simp
  · rw [he]
    exact abs_lt.mpr (hxc (i := i) (Set.mem_univ _))

/-- Lemma 3.4. A positive lower bound on the quadratic form at every nonzero
integer vector gives a determinant gap in every positive dimension. -/
theorem minkowski_gram_det {d : ℕ} (hd : 1 ≤ d) (G : Matrix (Fin d) (Fin d) ℝ)
    (hG : G.PosDef) (μ : ℝ) (hμ : 0 < μ)
    (hmin : ∀ z : Fin d → ℤ, z ≠ 0 →
      μ ≤ (fun i => (z i : ℝ)) ⬝ᵥ (G *ᵥ fun i => (z i : ℝ))) :
    (μ / d)^d ≤ G.det := by
  classical
  obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU
  have hdet : G.det = U.det ^ 2 := by rw [hU, det_mul, det_transpose, pow_two]
  have hu : U.det ≠ 0 := fun h => hG.det_pos.ne' (by simp [hdet, h])
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let r := Real.sqrt (μ / d)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hμ hd')
  have hr2 : r^2 = μ / d := Real.sq_sqrt (div_pos hμ hd').le
  by_contra! h
  have hvol : |U.det| < r ^ d := by
    have hh : |U.det| ^ 2 < (r ^ d) ^ 2 := by
      rw [sq_abs, ← hdet, ← pow_mul, Nat.mul_comm, pow_mul, hr2]
      exact h
    nlinarith [abs_nonneg U.det, pow_nonneg hr.le d]
  obtain ⟨z, hz, hzU⟩ := exists_integer_in_cube U hu hr hvol
  let x : Fin d → ℝ := fun i => z i
  have hq : x ⬝ᵥ (G *ᵥ x) = ∑ i, (U *ᵥ x) i ^ 2 := by
    rw [hU, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct, pow_two]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsum : ∑ i, (U *ᵥ x) i ^ 2 < ∑ _ : Fin d, r^2 := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
    exact sq_lt_sq' (abs_lt.mp (hzU i)).1 (abs_lt.mp (hzU i)).2
  have hm := hmin z hz
  change μ ≤ x ⬝ᵥ (G *ᵥ x) at hm
  rw [hq] at hm
  have hbad : μ < (d : ℝ) * (μ / d) := by simpa [hr2, nsmul_eq_mul] using hm.trans_lt hsum
  rw [show (d : ℝ) * (μ / d) = μ by field_simp] at hbad
  exact lt_irrefl _ hbad

private theorem product_error {d : ℕ} (a b : Fin d → ℝ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M) (he : ∀ i, |a i - b i| ≤ δ) :
    |∏ i, a i - ∏ i, b i| ≤ d * M^(d-1) * δ := by
  have h := (MultilinearMap.mkPiAlgebra ℝ (Fin d) ℝ).norm_image_sub_le_of_bound
    (C := 1) zero_le_one (fun m => by simp [MultilinearMap.mkPiAlgebra_apply, norm_prod]) a b
  have hmax : max ‖a‖ ‖b‖ ≤ M := max_le ((pi_norm_le_iff_of_nonneg hM).2 ha)
    ((pi_norm_le_iff_of_nonneg hM).2 hb)
  have hdiff : ‖a - b‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).2 he
  simp only [MultilinearMap.mkPiAlgebra_apply, Fintype.card_fin, one_mul, Real.norm_eq_abs] at h
  exact h.trans (by gcongr)

/-- Entrywise error δ implies the explicit Leibniz determinant error from Appendix C.
M bounds the entries of both matrices in absolute value. -/
theorem gram_det_error {d : ℕ} (A G : Matrix (Fin d) (Fin d) ℝ) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hA : ∀ i j, |A i j| ≤ M) (hG : ∀ i j, |G i j| ≤ M)
    (he : ∀ i j, |A i j - G i j| ≤ δ) :
    |A.det - G.det| ≤ (d.factorial : ℝ) * d * M^(d-1) * δ := by
  classical
  rw [det_apply, det_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin d), (d : ℝ) * M^(d-1) * δ := by
      apply Finset.sum_le_sum
      intro σ _
      have h := product_error (fun i => A (σ i) i) (fun i => G (σ i) i) hM hδ
        (fun i => hA _ _) (fun i => hG _ _) (fun i => he _ _)
      have hs (u : ℤˣ) (t : ℝ) : |u • t| = |t| := by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def]
      rwa [← smul_sub, hs]
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul, mul_assoc]

/-- A finite rational determinant comparison decides independence of a family of
vectors. The lower bound is required only on its nonzero integer combinations,
allowing dependent families as inputs. -/
theorem certified_gram_independence {d : ℕ} (hd : 1 ≤ d)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Fin d → E)
    (A : Matrix (Fin d) (Fin d) ℚ) (μ : ℚ) (hμ : 0 < μ)
    (hmin : ∀ z : Fin d → ℤ, (∑ i, (z i : ℝ) • v i) ≠ 0 →
      (μ : ℝ) ≤ ‖∑ i, (z i : ℝ) • v i‖ ^ 2)
    {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hsize : ∀ i j, |gram ℝ v i j| ≤ M - 1)
    (he : ∀ i j, |(A i j : ℝ) - gram ℝ v i j| ≤ δ)
    (hprec : δ ≤ min 1 (((μ : ℝ) / d) ^ d / (4 * d.factorial * d * M^(d-1)))) :
    (μ / d)^d / 2 ≤ A.det ↔ LinearIndependent ℝ v := by
  classical
  let G := gram ℝ v
  let D := ((μ : ℝ) / d)^d
  have hμ' : 0 < (μ : ℝ) := by exact_mod_cast hμ
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hD : 0 < D := pow_pos (div_pos hμ' hd') _
  have hpos : 0 < 4 * (d.factorial : ℝ) * d * M^(d-1) := by positivity
  have hbudget := (le_div_iff₀ hpos).mp (le_min_iff.mp hprec).2
  have hclose : |(A.det : ℝ) - G.det| ≤ D / 4 := by
    rw [Rat.cast_det]
    refine (gram_det_error _ G (M := M) (by linarith) hδ ?_ (fun i j => (hsize i j).trans (by linarith))
      he).trans ?_
    · intro i j
      calc
        _ ≤ |(A i j : ℝ) - G i j| + |G i j| := by simpa using abs_add_le ((A i j : ℝ) - G i j) (G i j)
        _ ≤ δ + (M - 1) := add_le_add (he i j) (hsize i j)
        _ ≤ M := by linarith [(le_min_iff.mp hprec).1]
    · dsimp [D]
      linarith only [hbudget]
  have test : D / 2 ≤ (A.det : ℝ) ↔ LinearIndependent ℝ v := by
    constructor
    · intro ha
      apply Matrix.linearIndependent_of_det_gram_ne_zero
      intro hz
      change G.det = 0 at hz
      rw [hz, sub_zero] at hclose
      linarith [le_abs_self (A.det : ℝ)]
    · intro hv
      have hgap : D ≤ G.det := by
        refine minkowski_gram_det hd G (posDef_gram_of_linearIndependent hv) _ hμ' ?_
        intro z hz
        let x : Fin d → ℝ := fun i => z i
        have hsum : ∑ i, x i • v i ≠ 0 := by
          intro hs
          apply hz
          funext i
          change z i = 0
          have hxi : (z i : ℝ) = 0 := Fintype.linearIndependent_iff.mp hv x hs i
          exact_mod_cast hxi
        have eq := star_dotProduct_gram_mulVec v x x
        simp only [star_trivial, real_inner_self_eq_norm_sq] at eq
        exact eq.symm ▸ hmin z hsum
      linarith [neg_le_of_abs_le hclose]
  dsimp [D] at test
  exact_mod_cast test

end EffectiveDML.Lattice
