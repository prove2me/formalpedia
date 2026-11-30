-- Prove2me | Theorems.hex_e0.hex_4a.Thm_CJ_map_inf_equiv
-- name    : CJ.map_inf_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:50:27.001641+00:00
-- url     : https://prove2.me/theorems/e04ae04e-a37a-4746-a23c-e11ed0229b09
-- title:
--   CJ: map inf equiv
-- statement:
--   The CJ construction uses the map inf equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseCoefJumpProof.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseCoefJumpProof.lean#L119-L121

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open CJ
variable {R X Y : Type} [Field R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]

theorem CJ.map_inf_equiv (e : X ≃ₗ[R] Y) (A C : Submodule R X) :
    (A ⊓ C).map (e : X →ₗ[R] Y) = A.map (e : X →ₗ[R] Y) ⊓ C.map (e : X →ₗ[R] Y) := by sorry
