# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.32`
manuscript (*The Dynamical Mordell–Lang Conjecture Is Decidable for Abelian Varieties and Curves
Under Split Polynomials, and Undecidable for 9 Commuting Unipotent Maps*, Dave Goel, December 8,
2026, 37 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

Both declarations in `comparator.json` are **100% unconditional** and depend strictly on Mathlib
and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`EffectiveDMLRegistry.fixed_variable_unipotent_equivalence`** (**Remark 4.11**, fixed-variable
   additive integer-matrix case, `rem:k2_unipotent`, lines `1079–1083`, proved via
   `EffectiveDML/Unipotent/{Defs,ForwardModel,Forward,BackwardNewton,Interpolation,Backward,ArithmeticCode,CodeMatrix,CodeEvaluation,CodeComputability,Search,Equivalence}.lean`):
   - Encodes `k`-variable integer polynomials `PolyCode k` and `k`-generator integer matrix
     hyperplane-hitting instances `HitCode k` (with declared dimension `dim u = u.1 + 1`, `k`
     commuting unipotent `d × d` integer matrices `(M_i - I)^d = 0`, initial vector `v`, and
     nonzero row `r ≠ 0`) as explicit finite lists (`Signed := ℕ × ℕ`). The decoder (`matrixAt`,
     `vectorAt`, `rowAt`) fills missing list entries with zero and ignores entries beyond the
     declared dimension `dim u`.
   - Proves total `ManyOneEquiv (@diophantineRoot k) (@unipotentHit k)` (both forward and
     backward reductions are Mathlib `Computable` total functions; `validHit` checks only the
     decoded `dim u × dim u` matrices and `dim u`-row, and the root-free fallback polynomial
     `unitCode k` applies specifically when the decoded data fail `validHit`, not based on raw
     list shapes).
   - Forward direction builds an explicit commuting unipotent matrix realization of every
     polynomial; backward direction shows the matrix orbit is a rational polynomial in the
     exponents, clears denominators with a single positive integer, and uses finite-grid
     interpolation plus terminating certificate search (`searchCode`, computability result with
     no efficiency claim).

2. **`EffectiveDMLRegistry.ramification_criterion`** (**Lemma 5.5** complete over `ℂ`,
   `lem:ramification_criterion`, lines `1129–1131`, proved via
   `EffectiveDML/Ramification/{Defs,Local,Criterion}.lean`):
   - Defines compositional iteration `polyIterate f n` (`f^{[n]}`), fiber vanishing order
     `localMultiplicity f z := (f - C (f.eval z)).rootMultiplicity z`, and affine conjugacy to
     the power map `AffineConjugatePower f d`.
   - Proves both clauses of Lemma 5.5 for any `f ∈ ℂ[X]` with `f.natDegree ≥ 2`:
     1. If there exists `B ≥ 1` such that for every `K` there exist `n ≥ K` and `z ∈ ℂ` with
        `localMultiplicity (polyIterate f n) z ≥ (f.natDegree : ℝ)^n / B`, then
        `AffineConjugatePower f f.natDegree`.
     2. If `a > 0` and `AffineConjugatePower (polyIterate f a) (f.natDegree ^ a)`, then
        `AffineConjugatePower f f.natDegree`.

## 2. Companion Library Modules (`EffectiveDML/`)

All 28 modules under `EffectiveDML/` (29 library modules including root `EffectiveDML.lean`; 30
zero-sorry proof modules with `RegistrySolution.lean`) compile with zero `sorry` and strictly
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditional companion results (imported by root `EffectiveDML.lean`):**
  - `Unipotent/{RationalDefs,RationalNewton,RationalBackward,RationalEquivalence,RationalPresentation}.lean`:
    **Remark 4.11** rational additive case (`rational_fixed_variable_equivalence` and
    `rational_family_representable`) — the same fixed-`k` `ManyOneEquiv` for common-denominator
    rational matrices, and full representability of arbitrary finite commuting unipotent rational
    families with identical hyperplane hits.
  - `Companion/{CyclicTransport,ReturnSets,Residues,SplitCoordinates}.lean`: **Theorem 4.9 &
    Remark 4.11** marked families — polynomial realization transport to powers of `2` in the
    split torus and integer multiples of any infinite-order abelian point (`forward_all_families`),
    non-semilinear return sets (`parabola_returns`, `torus_diagonal_returns`), and split
    free/torsion coordinate elimination into a single `k`-variable integer polynomial
    (`split_coordinate_elimination`).
  - `Lattice/Gram.lean`: **Lemma 3.4 & Appendix C** — Minkowski hypercube Gram determinant lower
    bound `det G ≥ (μ / d)^d` (`minkowski_gram_det`) and certified rational entrywise
    approximation test for linear independence (`certified_gram_independence`).
  - `Companion/Skolem.lean`: **Proposition 3.11** point-group computation
    (`elliptic_coordinate_hit`) — for a marked non-torsion rational point on a Weierstrass curve,
    the recurrence vanishes iff the first coordinate of the companion endomorphism hits the
    identity at every time.

- **Conditional companion module (NEVER imported by `EffectiveDML.lean`, `RegistryChallenge.lean`,
  or `RegistrySolution.lean`):**
  - `Companion/SkolemInput.lean`: Restates the zero-set clause of Alpöge's (2026, **UNREFEREED**)
    `SkolemProblem` statement as an explicit named `Prop` hypothesis and deduces
    `elliptic_returns_given_skolem`.

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- All arithmetic DML decision procedures, effective height/torsion/coset/lattice algorithms,
  pullback-or-periodic dichotomy, two-orbit intersections, `k = 2` decidability, and `k = 9`
  undecidability (**Main Theorems 1–3**, **Theorem 2.3**, **Lemmas 3.1, 3.3, 3.7, 3.9, 4.1, 4.3,
  4.6, 4.7, 5.1–5.4, 5.7, A.1, B.1**, **Theorems 3.2, 3.5, 3.6, 4.2, 4.4, 4.5, 4.8, 4.9
  [9-variable undecidability & full raw inverse reductions], 5.6, 5.8, 5.9**, **Propositions 3.8,
  3.10, 3.11 [Skolem-hardness], A.2**, and **Conjectures 6.1–6.3**).

## 4. Verification and Kernel Checking

The release was verified cold on Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) at
commit `2fa1bd3c292922524745df226d20627cf28713a8` (tree `c0eff218667ebbb936942e39d27d98d52357ed6e`;
all 31 other `.lean` files including all 30 zero-sorry proof modules, `comparator.json`, claim
maps, scripts, and build manifests carry over byte-identically to the final commit, while
`RegistryChallenge.lean` has a `0`-byte non-comment diff with `+8` docstring lines):

1. `bash scripts/check.sh` — **PASS** (`FROZEN_STATEMENTS_SHA256SUMS` 4/4 OK; source hygiene scan
   clean; `3,227` + `3,223` build jobs, `0` errors and `0` warnings across all `28` modules under
   `EffectiveDML/`, root `EffectiveDML.lean`, and `RegistrySolution.lean`; `15` distinct mapped
   declarations across `6` mapped rows, `32` unmapped; `AUDIT.md` matches; clean `git status`).
2. `lake env lean PrintAxioms.lean` & full-library axiom scan — **PASS**: both Comparator targets
   and all `128/128` public theorems (`126` library + `2` `RegistrySolution`) depend strictly on
   `[propext, Classical.choice, Quot.sound]`.
3. `bash scripts/kernel_replay.sh` + standalone `nanoda 0.4.32` — **PASS (7/7 kernels)**:
   - `leanchecker` olean replay: `28` modules under `EffectiveDML/` + `1` declaration-free root
     parent (`EffectiveDML.lean`) = `29` inventoried (`350 s`, peak RSS `2.8 GB`).
   - `leanexport`: `332/332` safe names covered (`missing=0`), `57,940` declaration records
     (`416,490,360` bytes, SHA-256 `d2a4c65d2b944771807cb74af3018283573a4d241b2ce0a70e7a1a8aae8a19dc`).
   - Accepted by all 6 export checkers (`leanchecker --from-export`,
     `leanchecker-paranoid --from-export`, `lean4lean --import` `57,937` decls, bundled `nanoda`
     `60,130` decls, `con-leche --verified` `57,940` decls, `con-ron --verified` `57,940` decls)
     plus standalone `nanoda 0.4.32` (`60,130` declarations, `0` errors).
4. Sandboxed `lake comparator --config=comparator.json` — **PASS (4/4 runs)**: standard mode
   (`Lean default`), external `nanoda 0.4.32` mode, `--paranoid` mode (all 6 kernels: `Lean
   paranoid`, `lean4lean` `48,873` decls, `nanoda`, `con-leche --verified` `48,876` decls,
   `con-ron --verified` `48,876` decls, `Lean default`), plus a mutated-definition negative control
   (mutating `signedVal` subtraction `- → +`) rejected cleanly (`exit 1`).
