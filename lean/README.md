# Lean 4 Formalization (`EffectiveDML`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization for *"The Dynamical Mordell–Lang Conjecture Is Decidable for Abelian Varieties and Curves Under Split Polynomials, and Undecidable for 9 Commuting Unipotent Maps"* (Dave Goel, v1.32, 37 pp.; Zenodo Concept DOI `10.5281/zenodo.24990639`, Hexagon `2612.00876`).

## Scope

- **Two standalone unconditional Palomar Comparator targets** (`RegistryChallenge.lean` / `RegistrySolution.lean` / `comparator.json`, 101-line pure term-mode Mathlib-only challenge, zero custom postulates):
  1. `EffectiveDMLRegistry.fixed_variable_unipotent_equivalence` — **Remark 4.11** (fixed-variable additive integer-matrix `ManyOneEquiv` between `k`-variable `H10(ℕ)` and commuting unipotent integer-matrix hyperplane hitting on total finite list encodings, where the decoder fills missing entries with zero and ignores entries beyond `dim u`, and the root-free fallback applies when the decoded data fail `validHit`).
  2. `EffectiveDMLRegistry.ramification_criterion` — **Lemma 5.5** complete over `ℂ` (persistent iterate ramification criterion for affine conjugacy to `X^d` and descent of power-map conjugacy from any positive iterate `f^{[a]}`).
- **Companion proof library (`28` modules under `EffectiveDML/`, `29` library modules including root `EffectiveDML.lean`, `30` zero-sorry proof modules with `RegistrySolution.lean`, strictly `[propext, Classical.choice, Quot.sound]`):**
  - **Unconditional:** Remark 4.11 rational additive `ManyOneEquiv` and rational family representability (`Unipotent/Rational*.lean`), Theorem 4.9 / Remark 4.11 marked-family transport and non-semilinear return sets (`Companion/{CyclicTransport,ReturnSets,Residues,SplitCoordinates}.lean`), Lemma 3.4 & Appendix C Minkowski Gram determinant bound and certified rational independence test (`Lattice/Gram.lean`), and Proposition 3.11 point-group coordinate hitting (`Companion/Skolem.lean`).
  - **Conditional on explicit named `Prop` hypothesis for Alpöge 2026 (UNREFEREED; NEVER imported by `EffectiveDML.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):** `Companion/SkolemInput.lean` (`elliptic_returns_given_skolem`).
- **Not formalized in Lean:** Main Theorems 1–3, Theorem 2.3, Lemmas 3.1, 3.3, 3.7, 3.9, 4.1, 4.3, 4.6, 4.7, 5.1–5.4, 5.7, A.1, B.1, Theorems 3.2, 3.5, 3.6, 4.2, 4.4, 4.5, 4.8, 4.9 (9-variable undecidability & full raw inverse reductions), 5.6, 5.8, 5.9, Propositions 3.8, 3.10, 3.11 (Skolem-hardness), A.2, and Conjectures 6.1–6.3.

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds library + solution, runs hygiene & CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # prints types & standard-only axiom reports for both targets
bash scripts/kernel_replay.sh  # replays all olean modules & export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details.
