/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.RationalBackward
import EffectiveDML.Unipotent.CodeRational
import EffectiveDML.Unipotent.Search
import EffectiveDML.Unipotent.Equivalence

/-! # Fixed-variable equivalence for additive unipotent automorphisms over the rationals -/

public section
namespace EffectiveDML

/-- Common-denominator rational matrices satisfy the same many-one equivalence.
The normalization factor in the value test is a positive power of the common
denominator, so zero testing survives the finite-grid comparison. -/
theorem rational_fixed_variable_equivalence (k : ℕ) :
    ManyOneEquiv (@diophantineRoot k) (@rationalUnipotentHit k) := by
  classical
  refine ⟨(fixed_variable_unipotent_equivalence k).1.trans (integral_reduces_rational k), ?_⟩
  let R := fun (u : RationalHitCode k) (z : ℕ × PolyCode k) =>
    ¬rationalValidHit u ∨ rationalGridMatch z.2 u (z.1+1)
  have hv := computablePred_rationalValidHit k
  have hR : ComputablePred (fun z : RationalHitCode k × (ℕ × PolyCode k) => R z.1 z.2) :=
    predicate_or (predicate_comp hv.not Computable.fst) (predicate_comp (computablePred_rationalGridMatch k)
      ((Computable.snd.comp Computable.snd).pair (Computable.fst.pair
        (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))))
  obtain ⟨choose,hc,hr⟩ := searchCode ((0,[]) : ℕ × PolyCode k) R hR (by
    intro u
    by_cases h : rationalValidHit u
    · obtain ⟨s,hs,p,hp⟩ := rationalValidHit_exists_scaled_code u h
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      exact ⟨(t,p), Or.inr fun n => hp _⟩
    · exact ⟨(0,[]), Or.inl h⟩)
  refine ⟨fun u => if rationalValidHit u then (choose u).2 else unitCode k, ?_, ?_⟩
  · simpa only [Bool.cond_decide] using hv.decide.cond (Computable.snd.comp hc)
      (Computable.const (unitCode k))
  · intro u
    by_cases h : rationalValidHit u
    · have hw := rationalGridMatch_sound _ _ _ h ((hr u).resolve_left (not_not_intro h))
      have hd : (rationalDen u : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.succ_ne_zero u.1)
      have hs : (((choose u).1+1 : ℕ) : ℤ) ≠ 0 := by positivity
      have hz (n : Fin k → ℕ) : orbitValue u.2 n = 0 ↔ evalCode (choose u).2 n = 0 := by
        have he := hw n
        constructor
        · intro ho
          rw [ho, mul_zero] at he
          exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hd)
        · intro hp
          rw [hp, zero_mul] at he
          exact (mul_eq_zero.mp he.symm).resolve_left hs
      simp [rationalUnipotentHit, diophantineRoot, h, hz]
    · simp [rationalUnipotentHit, h, unitCode_no_zero]

end EffectiveDML
