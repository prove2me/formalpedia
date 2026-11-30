-- Prove2me | Theorems.hex_fc.hex_8c.Thm_PI_VolStabSW_isReduced_tens_field
-- name    : PI.VolStabSW.isReduced_tens_field
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:35:48.244689+00:00
-- url     : https://prove2.me/theorems/fc8c0cde-d406-4104-8953-bcd3a4cbb5cc
-- title:
--   Vol Stab SW: is Reduced tens field
-- statement:
--   The Vol Stab SW construction uses the is Reduced tens field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/DensInfSS.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/DensInfSS.lean#L11-L15

import Mathlib
import Definitions.hex_c5.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensInfFS
import Definitions.hex_77.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensInfSS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct

theorem PI.VolStabSW.isReduced_tens_field (F E C : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Field C] [Algebra F C] : IsReduced (C ⊗[F] E) := by sorry
