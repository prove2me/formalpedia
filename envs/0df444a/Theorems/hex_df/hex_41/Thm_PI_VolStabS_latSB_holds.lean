-- Prove2me | Theorems.hex_df.hex_41.Thm_PI_VolStabS_latSB_holds
-- name    : PI.VolStabS.latSB_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:37:59.870958+00:00
-- url     : https://prove2.me/theorems/df415c2f-7d4a-54e7-a9c0-7d93db5eb4d2
-- title:
--   Vol Stab S: lat SB holds
-- statement:
--   The Vol Stab S construction uses the lat SB holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExOmTOfSteps.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExOmTOfSteps.lean#L14-L17

import Mathlib
import Definitions.hex_08.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocExOf
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_0d.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibFour
import Definitions.hex_d6.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibInf
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_35.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExOmTOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain

theorem PI.VolStabS.latSB_holds : LatSB := by sorry
