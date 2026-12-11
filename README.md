# Unipotent Hyperplane Hitting Equivalence and Polynomial Iterate Ramification Criterion (Effective DML, Remark 4.11 & Lemma 5.5) — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.32 (December 8, 2026)  
**Paper:** *The Dynamical Mordell–Lang Conjecture Is Decidable for Abelian Varieties and Curves Under Split Polynomials, and Undecidable for 9 Commuting Unipotent Maps* (37 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.24990639 (v1.32: https://doi.org/10.5281/zenodo.24991791)  
**Hexagon:** https://hexagonmath.org/2612.00876

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of two unconditional core engines from the paper together with a companion proof library (`28` modules under `lean/EffectiveDML/`, `29` library modules including root `lean/EffectiveDML.lean`, `30` zero-sorry proof modules with `lean/RegistrySolution.lean`):

- **Two standalone Palomar Comparator targets (`lean/RegistryChallenge.lean`, 101 lines, pure term-mode, 2 deliberate statement-side `sorry` placeholders, Mathlib-only, unconditional):**
  1. **`EffectiveDMLRegistry.fixed_variable_unipotent_equivalence`** (**Remark 4.11**, fixed-variable additive integer-matrix case): for every fixed `k ≥ 1`, proves total `ManyOneEquiv` (both reductions Mathlib `Computable` on explicit list encodings, where `matrixAt`/`vectorAt`/`rowAt` zero-pad missing entries and ignore entries beyond the declared dimension `dim u`, and the root-free fallback applies when the decoded data fail `validHit`) between existence of a natural-number root of a `k`-variable integer polynomial and hitting a nonzero-row hyperplane with `k` commuting unipotent integer matrices and an integer initial vector in variable positive dimension.
  2. **`EffectiveDMLRegistry.ramification_criterion`** (**Lemma 5.5** complete over `ℂ`): for every complex polynomial `f ∈ ℂ[X]` of degree `d ≥ 2`, proves both clauses: (i) persistent ramification within a constant factor `B ≥ 1` of `d^n` for arbitrarily large iterates `n` forces affine conjugacy to `X^d` (`AffineConjugatePower f d`); and (ii) affine conjugacy of any positive iterate `f^{[a]}` (`a > 0`) to `X^{d^a}` descends to affine conjugacy of `f` to `X^d`.

- **Unconditional companion library (`lean/EffectiveDML/`):**
  - `Unipotent/{RationalDefs,RationalNewton,RationalBackward,RationalEquivalence,RationalPresentation}.lean`: **Remark 4.11** rational additive extension — the same fixed-`k` `ManyOneEquiv` for common-denominator rational unipotent matrices, plus full representability (`rational_family_representable`) showing every finite commuting unipotent rational family has a normalized common-denominator code with identical hyperplane hits.
  - `Companion/{CyclicTransport,ReturnSets,Residues,SplitCoordinates}.lean`: **Theorem 4.9 & Remark 4.11** marked families — polynomial realization transport to powers of `2` in the split torus and integer multiples of any infinite-order abelian point (`forward_all_families`), non-semilinear return sets (`parabola_returns`, `torus_diagonal_returns`), and split free/torsion coordinate elimination (`split_coordinate_elimination`).
  - `Lattice/Gram.lean`: **Lemma 3.4 & Appendix C** — Minkowski hypercube Gram determinant lower bound `det G ≥ (μ / d)^d` (`minkowski_gram_det`) and certified rational entrywise approximation test for linear independence (`certified_gram_independence`).
  - `Companion/Skolem.lean`: **Proposition 3.11** point-group computation (`elliptic_coordinate_hit`) — for a marked non-torsion rational point on a Weierstrass curve, the recurrence vanishes iff the first coordinate of the companion endomorphism hits the identity.

- **Conditional companion module (`lean/EffectiveDML/Companion/SkolemInput.lean`, NEVER imported by `EffectiveDML.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):**
  Restates the zero-set clause of Alpöge's (2026, **UNREFEREED**) `SkolemProblem` statement as an explicit named `Prop` hypothesis and deduces `elliptic_returns_given_skolem`.

All 28 modules under `lean/EffectiveDML/`, root `lean/EffectiveDML.lean`, and `lean/RegistrySolution.lean` (30 zero-sorry proof modules total) build with zero `sorry`, zero custom Lean axioms, and zero `native_decide`, depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing two deliberate `sorry` placeholders.

**Not formalized in Lean:** All arithmetic DML decision procedures, effective Diophantine/height/torsion algorithms, pullback-or-periodic dichotomy, two-orbit intersection algorithms, `k = 2` decidability, and `k = 9` undecidability — specifically **Main Theorems 1–3**, **Theorem 2.3**, **Lemmas 3.1, 3.3, 3.7, 3.9, 4.1, 4.3, 4.6, 4.7, 5.1–5.4, 5.7, A.1, B.1**, **Theorems 3.2, 3.5, 3.6, 4.2, 4.4, 4.5, 4.8, 4.9 (9-variable undecidability / full inverse reductions), 5.6, 5.8, 5.9**, **Propositions 3.8, 3.10, 3.11 (Skolem-hardness), A.2**, and **Conjectures 6.1–6.3** — are NOT formalized in Lean.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`EffectiveDML/`), standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`), audit files (`AUDIT.md`, `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`), and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
