/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Companion.Skolem
public import Mathlib.Computability.Reduce

/-! # Conditional transfer of the cited Skolem zero-set clause -/

@[expose] public section
noncomputable section
namespace EffectiveDML.Skolem

/-- Recurrence supplied as two finite lists. Coefficient count fixes the
order, missing initial values are zero, and the order-zero sequence is zero. -/
def listValue (data : List ℤ × List ℤ) (n : ℕ) : ℤ :=
  if h : 0 < data.1.length then
    ((companionStep data.1.get)^[n] (fun i => data.2.getD i.val 0)) ⟨0,h⟩
  else 0

/-- The UNREFEREED zero-set clause used from Alpöge, December 7, 2026,
SkolemProblem.lean (SkolemZeroSet), as cited in Theorem 2.3(4).
The map is uniform in both input lists. A step zero in the source congruence
contributes only its base index. -/
def SkolemZeroSetInput : Prop :=
  ∃ report : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ),
    Computable report ∧ ∀ data n, listValue data n = 0 ↔
      n ∈ (report data).1 ∨ ∃ ap ∈ (report data).2, ap.1 ≤ n ∧ n % ap.2 = ap.1 % ap.2

/-- Given the cited zero-set clause, one computable report gives the exact
return set on every marked positive-order companion system. -/
theorem elliptic_returns_given_skolem (hS : SkolemZeroSetInput)
    (W : WeierstrassCurve.Affine ℚ) (P : W.Point) (hP : addOrderOf P = 0) :
    ∃ report : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable report ∧
      ∀ (cs vs : List ℤ) (h : 0 < cs.length) (n : ℕ),
        ((companionStep cs.get)^[n] (fun i : Fin cs.length => marked P (vs.getD i.val 0))) ⟨0,h⟩ = 0 ↔
        n ∈ (report (cs,vs)).1 ∨ ∃ ap ∈ (report (cs,vs)).2, ap.1 ≤ n ∧ n % ap.2 = ap.1 % ap.2 := by
  obtain ⟨report,hc,hs⟩ := hS
  refine ⟨report,hc,?_⟩
  intro cs vs h n
  rw [← hs]
  rw [iterate_marked]
  simp only [listValue, h, dite_true]
  exact marked_eq_zero_iff P hP _

end EffectiveDML.Skolem
