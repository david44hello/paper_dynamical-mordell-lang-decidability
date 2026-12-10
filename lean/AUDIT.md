# Kernel axiom audit

Lean reported dependencies for 15 distinct declarations in 6 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 32.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `EffectiveDML.CyclicTransport.forward_all_families` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDML.CyclicTransport.parabola_returns` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDML.Lattice.certified_gram_independence` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDML.Lattice.minkowski_gram_det` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDML.Ramification.affineConjugatePower_of_iterate` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDML.Ramification.ramification_criterion` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDML.Skolem.elliptic_coordinate_hit` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDML.Skolem.elliptic_returns_given_skolem` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDML.fixed_variable_unipotent_equivalence` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDML.rational_family_representable` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDML.rational_fixed_variable_equivalence` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDML.split_coordinate_elimination` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDML.torus_diagonal_returns` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDMLRegistry.fixed_variable_unipotent_equivalence` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveDMLRegistry.ramification_criterion` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
