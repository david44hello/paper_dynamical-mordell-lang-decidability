/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

import RegistrySolution

/-!
# Headline theorem checks and kernel dependency printout

Run `lake env lean PrintAxioms.lean` from `lean/` to inspect the exact types and kernel
dependencies of the compared equivalence and the separate library criterion.
-/

#check @EffectiveDMLRegistry.fixed_variable_unipotent_equivalence
#print axioms EffectiveDMLRegistry.fixed_variable_unipotent_equivalence

#check @EffectiveDMLRegistry.ramification_criterion
#print axioms EffectiveDMLRegistry.ramification_criterion
