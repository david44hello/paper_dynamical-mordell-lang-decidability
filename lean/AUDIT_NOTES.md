# Audit Notes (Paper v1.32)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.32`
LaTeX source of *The Dynamical Mordell–Lang Conjecture Is Decidable for Abelian Varieties and
Curves Under Split Polynomials, and Undecidable for 9 Commuting Unipotent Maps* (Dave Goel,
December 8, 2026; Zenodo `10.5281/zenodo.24991791`, Concept DOI `10.5281/zenodo.24990639`,
Hexagon `2612.00876`):

| File | MD5 |
| --- | --- |
| `effective_dml_090_v1.32_740ef4ad.tex` | `740ef4add0941f391740da13f274b130` |
| `effective_dml_090_v1.32_08fb3b28.pdf` | `08fb3b28dc708f0184bdd5a1d98f1dda` |

## External Inputs & Scope Caveats

1. **Two standalone Comparator targets (`RegistryChallenge.lean` / `RegistrySolution.lean`):**
   `EffectiveDMLRegistry.fixed_variable_unipotent_equivalence` (**Remark 4.11**, fixed-variable
   additive integer-matrix case) and `EffectiveDMLRegistry.ramification_criterion` (**Lemma 5.5**
   complete over `ℂ`) are **100% unconditional** and depend strictly on Mathlib and Lean's three
   standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `RegistryChallenge.lean` is 101
   lines, pure term-mode, with 2 deliberate statement-side `sorry` placeholders. The total list
   decoder (`matrixAt`, `vectorAt`, `rowAt`) fills missing entries with zero and ignores entries
   beyond the declared dimension `dim u`, and the backward reduction's root-free fallback applies
   specifically when the decoded data fail `validHit`.
2. **Unconditional companion library (`EffectiveDML/`):**
   - `Unipotent/Rational*.lean`: Remark 4.11 common-denominator rational matrix `ManyOneEquiv`
     (`rational_fixed_variable_equivalence`) and full representability of arbitrary finite
     commuting unipotent rational families (`rational_family_representable`).
   - `Companion/{CyclicTransport,ReturnSets,Residues,SplitCoordinates}.lean`: Theorem 4.9 /
     Remark 4.11 marked-family transport (`forward_all_families`), non-semilinear return sets
     (`parabola_returns`, `torus_diagonal_returns`), and split free/torsion coordinate elimination
     (`split_coordinate_elimination`).
   - `Lattice/Gram.lean`: Lemma 3.4 Minkowski hypercube Gram determinant lower bound
     (`minkowski_gram_det`) and Appendix C certified rational entrywise approximation test for
     linear independence (`certified_gram_independence`; supplies no height or torsion oracle on
     its own).
   - `Companion/Skolem.lean`: Proposition 3.11 point-group coordinate hitting
     (`elliptic_coordinate_hit`).
3. **Conditional companion module (`Companion/SkolemInput.lean` — NEVER imported by
   `EffectiveDML.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):**
   Restates the zero-set clause of Alpöge's (2026, **UNREFEREED**, December 7, 2026 statement
   archive) `SkolemProblem` statement as an explicit named `Prop` hypothesis (restated rather
   than copied because the original archive carries no license) and deduces
   `elliptic_returns_given_skolem`.
4. **Partial paper scope:**
   All arithmetic DML decision procedures, effective Diophantine/height/torsion algorithms,
   pullback-or-periodic dichotomy, two-orbit intersection algorithms, `k = 2` decidability, and
   `k = 9` undecidability (**Main Theorems 1–3**, **Theorem 2.3**, **Lemmas 3.1, 3.3, 3.7, 3.9,
   4.1, 4.3, 4.6, 4.7, 5.1–5.4, 5.7, A.1, B.1**, **Theorems 3.2, 3.5, 3.6, 4.2, 4.4, 4.5, 4.8,
   4.9 [9-variable undecidability & full raw inverse reductions], 5.6, 5.8, 5.9**, **Propositions
   3.8, 3.10, 3.11 [Skolem-hardness], A.2**, and **Conjectures 6.1–6.3**) are NOT formalized in
   Lean and are recorded honestly in `CLAIM_MAP.tsv`.
5. **Kernel & Comparator hygiene:**
   - Zero `sorry`, `admit`, `native_decide`, custom Lean postulates, or bare `import Mathlib` in
     `EffectiveDML/` or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the 2 deliberate statement-side `sorry`
     placeholders (101 lines, pure term-mode, `0` `:= by`).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
