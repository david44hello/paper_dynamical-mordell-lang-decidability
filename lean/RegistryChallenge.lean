/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Computability.Reduce
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Basic.Complex.Basic

/-! # Unipotent hyperplane hitting and ramification of polynomial iterates

The first statement is the fixed-variable additive integer-matrix instance of
Remark 4.11. It encodes both inputs by ordinary lists and asserts total
many-one reductions. The second statement is the polynomial criterion of
Lemma 5.5 over the complex numbers. -/

@[expose] public section
namespace EffectiveDMLRegistry

abbrev Signed := ℕ × ℕ
abbrev PolyCode (k : ℕ) := List (Signed × (Fin k → ℕ))
abbrev MatCode := List (List Signed)
/-- The first field gives the dimension minus one. The final fields encode
the initial vector and the row defining the hyperplane. -/
abbrev HitCode (k : ℕ) := ℕ × (Fin k → MatCode) × List Signed × List Signed

def signedVal (a : Signed) : ℤ := (a.1 : ℤ) - a.2

def evalCode {k : ℕ} (p : PolyCode k) (n : Fin k → ℕ) : ℤ :=
  (p.map fun t => signedVal t.1 * ∏ i, (n i : ℤ) ^ t.2 i).sum

def dim {k : ℕ} (u : HitCode k) : ℕ := u.1 + 1

/-- Decodes the `i`-th matrix into `dim u × dim u` integers, zero-padding missing rows or
columns and ignoring entries beyond `dim u`. -/
def matrixAt {k : ℕ} (u : HitCode k) (i : Fin k) : Matrix (Fin (dim u)) (Fin (dim u)) ℤ :=
  fun r c => signedVal (((u.2.1 i).getD r.val []).getD c.val (0,0))

/-- Decodes the initial vector of length `dim u`, zero-padding missing entries and ignoring
entries beyond `dim u`. -/
def vectorAt {k : ℕ} (u : HitCode k) : Fin (dim u) → ℤ :=
  fun r => signedVal (u.2.2.1.getD r.val (0,0))

/-- Decodes the hyperplane row of length `dim u`, zero-padding missing entries and ignoring
entries beyond `dim u`. -/
def rowAt {k : ℕ} (u : HitCode k) : Fin (dim u) → ℤ :=
  fun r => signedVal (u.2.2.2.getD r.val (0,0))

def orbitValue {k : ℕ} (u : HitCode k) (n : Fin k → ℕ) : ℤ :=
  dotProduct (rowAt u) (((List.ofFn fun i => matrixAt u i ^ n i).prod).mulVec (vectorAt u))

/-- Checks validity on the decoded `dim u × dim u` matrices and `dim u`-row (not raw list
shapes); a backward reduction's root-free fallback applies when decoded data fail `validHit`. -/
def validHit {k : ℕ} (u : HitCode k) : Prop :=
  rowAt u ≠ 0 ∧ (∀ i, (matrixAt u i - 1) ^ dim u = 0) ∧
  ∀ i j, Commute (matrixAt u i) (matrixAt u j)

def diophantineRoot {k : ℕ} (p : PolyCode k) : Prop := ∃ n, evalCode p n = 0

def unipotentHit {k : ℕ} (u : HitCode k) : Prop := validHit u ∧ ∃ n, orbitValue u n = 0

/-- Fixed-variable equivalence between Diophantine solvability on the natural
orthant and hitting a codimension-one additive subgroup by commuting unipotent
integer matrices in variable dimension. -/
theorem fixed_variable_unipotent_equivalence (k : ℕ) (_hk : 1 ≤ k) :
    ManyOneEquiv (@diophantineRoot k) (@unipotentHit k) :=
  sorry

open Polynomial
noncomputable section

/-- Compositional iteration, starting at the identity polynomial. -/
def polyIterate (f : ℂ[X]) : ℕ → ℂ[X]
  | 0 => X
  | n + 1 => (polyIterate f n).comp f

/-- Order of vanishing of the fiber polynomial at the chosen point. -/
def localMultiplicity (f : ℂ[X]) (z : ℂ) : ℕ :=
  (f - C (f.eval z)).rootMultiplicity z

/-- An invertible affine change of coordinates intertwines the power map and f. -/
def AffineConjugatePower (f : ℂ[X]) (d : ℕ) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ f.comp (C a * X + C b) = (C a * X + C b).comp (X ^ d)

/-- Lemma 5.5. Persistent ramification within a constant factor of the full
iterate degree forces affine conjugacy to the power map. The same rigidity
holds when a positive iterate is itself conjugate to a power. -/
theorem ramification_criterion (f : ℂ[X]) (hd : 2 ≤ f.natDegree) :
    ((∃ B : ℝ, 1 ≤ B ∧ ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ ∃ z : ℂ,
        (f.natDegree : ℝ) ^ n / B ≤ localMultiplicity (polyIterate f n) z) →
      AffineConjugatePower f f.natDegree) ∧
    (∀ a : ℕ, 0 < a → AffineConjugatePower (polyIterate f a) (f.natDegree ^ a) →
      AffineConjugatePower f f.natDegree) :=
  sorry

end
end EffectiveDMLRegistry
