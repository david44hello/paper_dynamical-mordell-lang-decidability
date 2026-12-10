/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.Defs

/-! # Computable extraction of orbit and polynomial codes from finite certificates -/

@[expose] public section
namespace EffectiveDML

theorem predicate_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  classical
  exact (hp.decide.comp hf).computablePred

private theorem predicate_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred (fun a => p a ∧ q a) := by
  classical
  apply Computable.computablePred
  apply (Primrec.and.to_comp.comp hp.decide hq.decide).of_eq
  intro x
  by_cases h₁ : p x <;> by_cases h₂ : q x <;> simp [h₁, h₂]

theorem predicate_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred (fun a => p a ∨ q a) := by
  classical
  apply Computable.computablePred
  apply (Primrec.or.to_comp.comp hp.decide hq.decide).of_eq
  intro x
  by_cases h₁ : p x <;> by_cases h₂ : q x <;> simp [h₁, h₂]

/-- Total effective choice for an everywhere inhabited computable relation
on ordinary primitive-recursive encodings. -/
theorem searchCode {α β : Type*} [Primcodable α] [Primcodable β] (fallback : β)
    (R : α → β → Prop) (hR : ComputablePred (fun z : α × β => R z.1 z.2))
    (hex : ∀ a, ∃ b, R a b) :
    ∃ f : α → β, Computable f ∧ ∀ a, R a (f a) := by
  classical
  let get := fun n : ℕ => (Encodable.decode (α := β) n).getD fallback
  have hg : Computable get := Computable.option_getD Primrec.decode.to_comp (Computable.const _)
  have ht (a : α) : ∃ n, R a (get n) := by
    obtain ⟨b, hb⟩ := hex a
    exact ⟨Encodable.encode b, by simpa [get] using hb⟩
  have hc := Computable.find (P := fun a n => R a (get n))
    (predicate_comp hR (Computable.fst.pair (hg.comp Computable.snd))) ht
  exact ⟨_, hg.comp hc, fun a => Nat.find_spec (ht a)⟩

def unitCode (k : ℕ) : PolyCode k := [((1,0), fun _ => 0)]

theorem unitCode_no_zero (k : ℕ) : ¬ diophantineRoot (unitCode k) := by
  rintro ⟨n, hn⟩
  simp [evalCode, unitCode, signedVal] at hn

/-- Reconstruct both total many-one maps by searching certified finite grids.
Polynomial representability and grid completeness are used to establish termination
and correctness of the searches. -/
theorem reductions_of_grid_certificates (k : ℕ)
    (hvalid : ComputablePred (@validHit k))
    (hmatch : ComputablePred (fun t : PolyCode k × HitCode k × ℕ => gridMatch t.1 t.2.1 t.2.2))
    (hforward : ∀ p : PolyCode k, ∃ u : HitCode k, validHit u ∧ ∀ n, orbitValue u n = evalCode p n)
    (hbackward : ∀ u : HitCode k, validHit u → ∃ s : ℕ, 0 < s ∧ ∃ p : PolyCode k,
      ∀ n, evalCode p n = (s : ℤ) * orbitValue u n)
    (hgrid : ∀ (p : PolyCode k) (u : HitCode k) (s : ℕ), validHit u → gridMatch p u s →
      ∀ n, evalCode p n = (s : ℤ) * orbitValue u n) :
    ManyOneEquiv (@diophantineRoot k) (@unipotentHit k) := by
  classical
  let F := fun (p : PolyCode k) (u : HitCode k) => validHit u ∧ gridMatch p u 1
  have hF : ComputablePred (fun z : PolyCode k × HitCode k => F z.1 z.2) :=
    predicate_and (predicate_comp hvalid Computable.snd) (predicate_comp hmatch
      (Computable.fst.pair (Computable.snd.pair (Computable.const 1))))
  obtain ⟨encode, he, hf⟩ := searchCode (default : HitCode k) F hF (by
    intro p
    obtain ⟨u, hu, h⟩ := hforward p
    exact ⟨u, hu, fun t => by simp [h]⟩)
  let R := fun (u : HitCode k) (z : ℕ × PolyCode k) => ¬validHit u ∨ gridMatch z.2 u (z.1 + 1)
  have hR : ComputablePred (fun z : HitCode k × (ℕ × PolyCode k) => R z.1 z.2) :=
    predicate_or (predicate_comp hvalid.not Computable.fst) (predicate_comp hmatch
      ((Computable.snd.comp Computable.snd).pair (Computable.fst.pair
        (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))))
  obtain ⟨choose, hc, hr⟩ := searchCode ((0, []) : ℕ × PolyCode k) R hR (by
    intro u
    by_cases hv : validHit u
    · obtain ⟨s, hs, p, h⟩ := hbackward u hv
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      exact ⟨(t,p), Or.inr (fun n => h _)⟩
    · exact ⟨(0,[]), Or.inl hv⟩)
  refine ⟨⟨encode, he, ?_⟩, ⟨fun u => if validHit u then (choose u).2 else unitCode k, ?_, ?_⟩⟩
  · intro p
    obtain ⟨hv, hg⟩ := hf p
    have h := hgrid p _ 1 hv hg
    simp only [Nat.cast_one, one_mul] at h
    simp [diophantineRoot, unipotentHit, hv, h]
  · simpa only [Bool.cond_decide] using hvalid.decide.cond (Computable.snd.comp hc)
      (Computable.const (unitCode k))
  · intro u
    by_cases hv : validHit u
    · simp only [ite_eq_left hv]
      have h := hgrid _ u _ hv ((hr u).resolve_left (not_not_intro hv))
      have hs : ((choose u).1 : ℤ) + 1 ≠ 0 := by omega
      simp [unipotentHit, diophantineRoot, hv, h, hs]
    · simp [hv, unipotentHit, unitCode_no_zero]

end EffectiveDML
