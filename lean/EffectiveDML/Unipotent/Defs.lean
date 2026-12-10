/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Computability.Reduce
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic

/-! # Finite integer encodings of polynomials and hyperplane orbit problems -/

@[expose] public section
namespace EffectiveDML

abbrev Signed := ℕ × ℕ
abbrev PolyCode (k : ℕ) := List (Signed × (Fin k → ℕ))
abbrev MatCode := List (List Signed)
/-- The first field gives the dimension minus one. The final fields encode
the initial vector and the row defining the hyperplane. -/
abbrev HitCode (k : ℕ) := ℕ × (Fin k → MatCode) × List Signed × List Signed

def signedVal (a : Signed) : ℤ := (a.1 : ℤ) - a.2

def evalCode {k : ℕ} (p : PolyCode k) (n : Fin k → ℕ) : ℤ :=
  (p.map fun t => signedVal t.1 * ∏ i, (n i : ℤ) ^ t.2 i).sum

def coordDegree {k : ℕ} (p : PolyCode k) : ℕ :=
  (p.map fun t => (List.ofFn t.2).foldl max 0).foldl max 0

def dim {k : ℕ} (u : HitCode k) : ℕ := u.1 + 1

def matrixAt {k : ℕ} (u : HitCode k) (i : Fin k) : Matrix (Fin (dim u)) (Fin (dim u)) ℤ :=
  fun r c => signedVal (((u.2.1 i).getD r.val []).getD c.val (0,0))

def vectorAt {k : ℕ} (u : HitCode k) : Fin (dim u) → ℤ :=
  fun r => signedVal (u.2.2.1.getD r.val (0,0))

def rowAt {k : ℕ} (u : HitCode k) : Fin (dim u) → ℤ :=
  fun r => signedVal (u.2.2.2.getD r.val (0,0))

def orbitValue {k : ℕ} (u : HitCode k) (n : Fin k → ℕ) : ℤ :=
  dotProduct (rowAt u) (((List.ofFn fun i => matrixAt u i ^ n i).prod).mulVec (vectorAt u))

def validHit {k : ℕ} (u : HitCode k) : Prop :=
  rowAt u ≠ 0 ∧ (∀ i, (matrixAt u i - 1) ^ dim u = 0) ∧
  ∀ i j, Commute (matrixAt u i) (matrixAt u j)

def diophantineRoot {k : ℕ} (p : PolyCode k) : Prop := ∃ n, evalCode p n = 0

def unipotentHit {k : ℕ} (u : HitCode k) : Prop := validHit u ∧ ∃ n, orbitValue u n = 0

/-- A finite interpolation grid, shared by both directions of the reduction. -/
def gridWidth {k : ℕ} (p : PolyCode k) (u : HitCode k) : ℕ :=
  max (coordDegree p + 1) (dim u)

def gridMatch {k : ℕ} (p : PolyCode k) (u : HitCode k) (scale : ℕ) : Prop :=
  ∀ t : Fin k → Fin (gridWidth p u),
    evalCode p (fun i => (t i).val) = (scale : ℤ) * orbitValue u (fun i => (t i).val)

end EffectiveDML
