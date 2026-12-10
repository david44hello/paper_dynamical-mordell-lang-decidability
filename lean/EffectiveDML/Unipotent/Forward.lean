/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.Defs
import EffectiveDML.Unipotent.ForwardModel
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi

/-! # Realizing polynomial values as commuting unipotent orbit coordinates

For the forward direction of the unipotent reduction in Effective DML v1.32,
encode the block action on a finite basis by the signed lists of `HitCode`.
-/

namespace EffectiveDML
open Matrix Polynomial Forward

private def encodeInt : ℤ → Signed
  | .ofNat m => (m, 0)
  | .negSucc m => (0, m + 1)

private theorem decode_encode (z : ℤ) : signedVal (encodeInt z) = z := by
  cases z <;> simp [encodeInt, signedVal]
  omega

private theorem ofFn_getD {α : Type*} {d : ℕ} (f : Fin d → α) (i : Fin d) (a : α) :
    (List.ofFn f).getD i.val a = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- Splitting parameters into unit directions gives exactly the ordered product
of powers used by the raw code, also for an empty generator list. -/
private theorem coordinate_product {k : ℕ} {M : Type*} [Monoid M] (A : Times k → M)
    (hz : A 0 = 1) (ha : ∀ x y, A (x + y) = A x * A y) (n : Times k) :
    (List.ofFn fun i => A (Pi.single i 1) ^ n i).prod = A n := by
  have hpow (i : Fin k) (m : ℕ) : A (Pi.single i 1) ^ m = A (Pi.single i m) := by
    induction m with
    | zero => simp [hz]
    | succ m ih => rw [pow_succ, ih, ← ha, ← Pi.single_add]
  have hlist (l : List (Times k)) : (l.map A).prod = A l.sum := by
    induction l with
    | nil => simp [hz]
    | cons a l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ha, ih]
  calc
    _ = ((List.ofFn fun i => Pi.single i (n i)).map A).prod := by
      simp only [List.map_ofFn, Function.comp_def, hpow]
    _ = A _ := hlist _
    _ = A n := by rw [List.sum_ofFn, Finset.univ_sum_single]

/-- Every integer polynomial code in any finite number of variables is
realized pointwise by the signed-list encoding of a valid unipotent orbit. -/
public theorem forward_realizability {k : ℕ} (p : PolyCode k) :
    ∃ u : HitCode k, validHit u ∧ ∀ n, orbitValue u n = evalCode p n := by
  let R := modelOfCode p
  have hpos : 0 < Fintype.card R.Index := by
    apply Fintype.card_pos_iff.mpr
    by_contra! hempty
    exact R.row_ne (funext fun i => isEmptyElim i)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e := (Fintype.equivFin R.Index).trans (finCongr hd)
  let φ := reindexRingEquiv ℤ e
  let A (x : Times k) := φ (R.act x)
  let v := R.start ∘ e.symm
  let r := R.row ∘ e.symm
  let u : HitCode k := (d,
    fun i => List.ofFn fun a => List.ofFn fun b => encodeInt (A (Pi.single i 1) a b),
    List.ofFn fun a => encodeInt (v a), List.ofFn fun a => encodeInt (r a))
  have hm (i : Fin k) : matrixAt u i = A (Pi.single i 1) := by
    ext a b
    change Fin d.succ at a b
    simp only [matrixAt, u, ofFn_getD, decode_encode]
  have hv : vectorAt u = v := by
    funext a
    change Fin d.succ at a
    simp only [vectorAt, u, ofFn_getD, decode_encode]
  have hr : rowAt u = r := by
    funext a
    change Fin d.succ at a
    simp only [rowAt, u, ofFn_getD, decode_encode]
  have hz : A 0 = 1 := by simp only [A, R.act_zero, map_one]
  have ha (x y : Times k) : A (x + y) = A x * A y := by simp only [A, R.act_add, map_mul]
  refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hr]
    intro h
    apply R.row_ne
    funext i
    have hi : r (e i) = 0 := congrFun h (e i)
    simpa [r] using hi
  · intro i
    let x : Times k := Pi.single i 1
    have hnil := (R.act x - 1).aeval_self_charpoly
    rw [R.char_shift, map_pow, aeval_X, hd] at hnil
    change (matrixAt u i - 1) ^ (d + 1) = 0
    rw [hm]
    change (φ (R.act x) - 1) ^ d.succ = 0
    simpa only [map_pow, map_sub, map_one, map_zero] using congrArg φ hnil
  · intro i j
    rw [hm, hm]
    exact show A _ * A _ = A _ * A _ by rw [← ha, add_comm, ha]
  · intro n
    unfold orbitValue
    simp only [hr, hv, hm]
    change dotProduct r ((List.ofFn fun i => A (Pi.single i 1) ^ n i).prod.mulVec v) = _
    rw [coordinate_product A hz ha]
    change dotProduct (R.row ∘ e.symm)
      (((R.act n).submatrix e.symm e.symm).mulVec (R.start ∘ e.symm)) = _
    rw [submatrix_mulVec_equiv]
    rw [comp_equiv_dotProduct_comp_equiv]
    have cancel : (R.start ∘ e.symm) ∘ e = R.start := by
      funext i
      simp [Function.comp_def]
    simpa only [Equiv.symm_symm, cancel] using R.reads n

end EffectiveDML
