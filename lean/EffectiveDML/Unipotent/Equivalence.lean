/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EffectiveDML.Unipotent.Defs
import EffectiveDML.Unipotent.Backward
import EffectiveDML.Unipotent.CodeComputability
import EffectiveDML.Unipotent.Forward
import EffectiveDML.Unipotent.Search

/-! # Fixed-variable Diophantine solvability and unipotent hyperplane hitting -/

public section
namespace EffectiveDML

/-- The two total computable many-one maps preserve the number of exponents.
The result also covers the case of a constant polynomial and no generators. -/
theorem fixed_variable_unipotent_equivalence (k : ℕ) :
    ManyOneEquiv (@diophantineRoot k) (@unipotentHit k) :=
  reductions_of_grid_certificates k (computablePred_validHit k) (computablePred_gridMatch k)
    forward_realizability validHit_exists_scaled_code gridMatch_sound

end EffectiveDML
