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
     hyperplane-hitting instances `HitCode k` (with dimension `d = u.1 + 1`, `k` commuting
     unipotent `d × d` integer matrices `(M_i - I)^d = 0`, initial vector `v`, and nonzero row
     `r ≠ 0`) as explicit finite lists (`Signed := ℕ × ℕ`).
   - Proves total `ManyOneEquiv (@diophantineRoot k) (@unipotentHit k)` (both forward and
     backward reductions are Mathlib `Computable` total functions; invalid `HitCode k` inputs map
     to a fixed zero-free polynomial `unitCode k`).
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

## 4. Verification

Pending independent statement audit and cold verification receipts (`scripts/check.sh`,
`PrintAxioms.lean`, `scripts/kernel_replay.sh` + standalone `nanoda 0.4.32`, and sandboxed
`bwrap` `lake comparator`).
