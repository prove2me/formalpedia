-- Prove2me | Theorems.hex_e2.hex_02.Thm_PI_FRS_relevScalar_of
-- name    : PI.FRS.relevScalar_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:05:55.929879+00:00
-- url     : https://prove2.me/theorems/e2028f0d-3803-5aeb-89df-2567387fdaa8
-- title:
--   FRS: relev Scalar of
-- statement:
--   The FRS construction uses the relev Scalar of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/Assemble.lean#L10-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/Assemble.lean#L10-L59

import Mathlib
import Definitions.hex_f1.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_XvMemLieN
import Definitions.hex_f0.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell

theorem PI.FRS.relevScalar_of (hD : DualExists) (hA : CoefAdd) (hS : CoefSmul) (hE : CoefE)
    (hL : CoefLow) (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] [Algebra K E] :
    RelevScalar E K := by sorry
