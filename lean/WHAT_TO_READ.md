# Fixed-variable Diophantine roots and unipotent hyperplane hitting

For each fixed k ≥ 1, two existence questions have total computable
many-one reductions to one another. Does an integer polynomial in k
variables vanish at a tuple of natural numbers? Can nonnegative powers of
k commuting unipotent integer matrices send an integer vector into the
kernel of a nonzero integer row? Both reductions preserve k. The matrix
dimension is positive and may vary.

The only compared statement is `EffectiveDMLRegistry.fixed_variable_unipotent_equivalence`,
the additive integer-matrix case of [Remark 4.11, page 21](https://doi.org/10.5281/zenodo.24991791).
A root corresponds to a hit. The hitting set is empty exactly when there is
no corresponding root.

## Reading the input

In [the challenge](RegistryChallenge.lean), each signed integer is a pair of
natural numbers interpreted by subtraction. A polynomial is a finite list
of coefficients and exponent tuples. The first field of a hitting instance
is the dimension d minus one. The decoder pads missing entries with zero
and ignores entries beyond d. The predicate `validHit` tests the decoded
matrices and row. The row must be nonzero, each matrix A must satisfy
(A − I)ᵈ = 0, and the matrices must commute pairwise.

For example, in dimension two the matrix with rows (1,1) and (0,1)
takes (0,1) to (n,1) after n iterations. The row (1,−3) vanishes on this
orbit exactly at n = 3, matching the polynomial n − 3.

## The two directions

- The [forward construction](EffectiveDML/Unipotent/Forward.lean) realizes
  polynomial evaluation by commuting unipotent matrices.
- In the [reverse construction](EffectiveDML/Unipotent/Backward.lean) the
  orbit value is polynomial in the exponents over the rationals.
  Multiplication by a common positive integer clears denominators without
  changing its zero set. When the decoded data fail `validHit`, the reverse
  map uses the constant polynomial one. A short list by itself does not
  trigger this fallback.

[Search](EffectiveDML/Unipotent/Search.lean) supplies terminating certificate
search using a finite interpolation grid. [Equivalence](EffectiveDML/Unipotent/Equivalence.lean)
combines the constructions. The statement is about computability. It gives
no efficiency bound, decision procedure for two variables or undecidability
proof for nine maps.

## Supporting library and checks

The [claim map](CLAIM_MAP.tsv) keeps the rational extensions and the
ramification criterion in the library. The isolated Skolem hypothesis
is described in the [proof notes](AUDIT_NOTES.md). It is outside the
comparison. The only statement placeholder is in `RegistryChallenge.lean`.

Run `bash scripts/check.sh` from this directory. The command audits 15
declarations in six mapped rows. With Comparator installed, run
`lake comparator --config=comparator.json`. To see the types and axioms
for the selected result and the separate ramification criterion, run
`lake env lean PrintAxioms.lean`.

The revised build passed with one warning for the intentional placeholder.
Standard and paranoid comparison both accepted the single selected theorem.
Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`.

The earlier probe of the unchanged library and solution checked 128
declarations. The library export covered all 332 requested safe names and
contained 57,940 records including dependencies. One additional declaration
was covered by native replay only.
All seven export checker runs passed. Lean ran in default and paranoid
modes, followed by lean4lean, bundled NanoDa, con-leche and con-ron.
Standalone NanoDa 0.4.32 checked the same export separately. The two
NanoDa runs use one implementation.
