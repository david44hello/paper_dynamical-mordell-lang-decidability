/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.Defs

/-! # Common-denominator codes for rational unipotent orbits

Companion encoding. The matrix numerator tables, integral point and integral
hyperplane row use the signed integer representation. A natural number cast
into the matrix ring denotes that scalar times the identity.
-/

@[expose] public section
namespace EffectiveDML

abbrev RationalHitCode (k : ℕ) := ℕ × HitCode k

def rationalDen {k : ℕ} (u : RationalHitCode k) : ℕ := u.1 + 1

def rationalValidHit {k : ℕ} (u : RationalHitCode k) : Prop :=
  rowAt u.2 ≠ 0 ∧ (∀ i, (matrixAt u.2 i - (rationalDen u : ℕ)) ^ dim u.2 = 0) ∧
    ∀ i j, Commute (matrixAt u.2 i) (matrixAt u.2 j)

def rationalUnipotentHit {k : ℕ} (u : RationalHitCode k) : Prop :=
  rationalValidHit u ∧ ∃ n, orbitValue u.2 n = 0

def rationalGridMatch {k : ℕ} (p : PolyCode k) (u : RationalHitCode k) (s : ℕ) : Prop :=
  ∀ t : Fin k → Fin (gridWidth p u.2),
    evalCode p (fun i => (t i).val) * (rationalDen u : ℤ) ^ (∑ i, (t i).val) =
      (s : ℤ) * orbitValue u.2 (fun i => (t i).val)

end EffectiveDML
