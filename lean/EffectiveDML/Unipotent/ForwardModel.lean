/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Block representations of integer polynomial functions -/

@[expose] public section
noncomputable section

namespace EffectiveDML.Forward
open Matrix Polynomial

variable {k : ℕ}
abbrev Times (k : ℕ) := Fin k → ℕ

/-- A representation of the entire additive parameter monoid, with a scalar
matrix coefficient and a characteristic polynomial certificate for each shift. -/
structure Model (f : Times k → ℤ) where
  Index : Type
  [finiteIndex : Fintype Index]
  [decIndex : DecidableEq Index]
  act : Times k → Matrix Index Index ℤ
  act_zero : act 0 = 1
  act_add (x y) : act (x + y) = act x * act y
  char_shift (x) : (act x - 1).charpoly = X ^ Fintype.card Index
  row : Index → ℤ
  start : Index → ℤ
  row_ne : row ≠ 0
  reads (x) : dotProduct row ((act x).mulVec start) = f x

attribute [instance] Model.finiteIndex Model.decIndex

def constant (c : ℤ) : Model (k := k) (fun _ => c) where
  Index := Unit
  act _ := 1
  act_zero := rfl
  act_add _ _ := (one_mul _).symm
  char_shift _ := by rw [sub_self, charpoly_zero]
  row := fun _ => 1
  start := fun _ => c
  row_ne h := one_ne_zero (congrFun h ())
  reads _ := by simp [dotProduct]

private theorem block_shift {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (D : Matrix κ κ ℤ) :
    (fromBlocks A B 0 D - 1).charpoly = (A - 1).charpoly * (D - 1).charpoly := by
  have eqn : fromBlocks A B 0 D - 1 = fromBlocks (A - 1) B 0 (D - 1) := by
    rw [← fromBlocks_one (α := ℤ) (l := ι) (m := κ), sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add]
    simp [sub_eq_add_neg]
  rw [eqn, charpoly_fromBlocks_zero₂₁]

theorem row_sum_ne {ι κ : Type} (r : ι → ℤ) (s : κ → ℤ) (hr : r ≠ 0) :
    Sum.elim r s ≠ 0 := fun h => hr (funext fun i => congrFun h (.inl i))

def add {f g : Times k → ℤ} (F : Model f) (G : Model g) : Model (fun x => f x + g x) where
  Index := F.Index ⊕ G.Index
  act x := fromBlocks (F.act x) 0 0 (G.act x)
  act_zero := by rw [F.act_zero, G.act_zero, fromBlocks_one]
  act_add x y := by simp [F.act_add, G.act_add, fromBlocks_multiply]
  char_shift x := by rw [block_shift, F.char_shift, G.char_shift, ← pow_add, Fintype.card_sum]
  row := Sum.elim F.row G.row
  start := Sum.elim F.start G.start
  row_ne := row_sum_ne _ _ F.row_ne
  reads x := by simp [fromBlocks_mulVec, Function.comp_def, F.reads, G.reads]

/-- Doubling the state represents multiplication by a coordinate. In the
upper-right block the translation reads `x i` copies of the original action. -/
def mulCoord {f : Times k → ℤ} (F : Model f) (i : Fin k) :
    Model (fun x => (x i : ℤ) * f x) where
  Index := F.Index ⊕ F.Index
  act x := fromBlocks (F.act x) ((x i : ℤ) • F.act x) 0 (F.act x)
  act_zero := by simp [F.act_zero, fromBlocks_one]
  act_add x y := by
    simp only [Pi.add_apply, Nat.cast_add, add_smul, F.act_add, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add, smul_mul_assoc, mul_smul_comm, add_comm]
  char_shift x := by rw [block_shift, F.char_shift, ← pow_add, Fintype.card_sum]
  row := Sum.elim F.row 0
  start := Sum.elim 0 F.start
  row_ne := row_sum_ne _ _ F.row_ne
  reads x := by
    rw [fromBlocks_mulVec]
    change dotProduct (Sum.elim F.row 0)
      (Sum.elim (F.act x *ᵥ 0 + ((x i : ℤ) • F.act x) *ᵥ F.start)
        (0 *ᵥ (0 : F.Index → ℤ) + F.act x *ᵥ F.start)) = _
    rw [sumElim_dotProduct_sumElim, zero_dotProduct, add_zero, mulVec_zero, zero_add,
      smul_mulVec, dotProduct_smul, F.reads, smul_eq_mul]

/-- Build a term from a coefficient by adjoining its factors one at a time. -/
def mulCoordPow {f : Times k → ℤ} (F : Model f) (i : Fin k) (d : ℕ) :
    Model (fun x => (x i : ℤ) ^ d * f x) := by
  induction d with
  | zero => simpa using F
  | succ d ih => simpa only [pow_succ', mul_assoc] using mulCoord ih i

def term (c : ℤ) (d : Fin k → ℕ) (s : Finset (Fin k)) :
    Model (fun x => c * ∏ i ∈ s, (x i : ℤ) ^ d i) := by
  classical
  apply Classical.choice
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using constant (k := k) c⟩
  | @insert i s hi ih =>
    obtain ⟨G⟩ := ih
    exact ⟨by simpa only [Finset.prod_insert hi, mul_left_comm] using mulCoordPow G i (d i)⟩

/-- Every code has a finite-dimensional block representation, including the
empty code and codes with zero coefficients or zero variables. -/
def modelOfCode (p : PolyCode k) : Model (evalCode p) := by
  induction p with
  | nil => exact constant 0
  | cons t p ih =>
    have expand : evalCode (t :: p) =
        (fun x => signedVal t.1 * (∏ i, (x i : ℤ) ^ t.2 i) + evalCode p x) := by
      funext x
      simp [evalCode]
    rw [expand]
    exact add (term (signedVal t.1) t.2 Finset.univ) ih

end EffectiveDML.Forward
