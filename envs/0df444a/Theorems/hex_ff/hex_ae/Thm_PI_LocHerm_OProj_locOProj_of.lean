-- Prove2me | Theorems.hex_ff.hex_ae.Thm_PI_LocHerm_OProj_locOProj_of
-- name    : PI.LocHerm.OProj.locOProj_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:59:35.347512+00:00
-- url     : https://prove2.me/theorems/ffaeb79d-8e68-4a5d-a1d2-7b73bc48518c
-- title:
--   OProj: loc OProj of
-- statement:
--   The OProj construction uses the loc OProj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalOrderProjection/LocOProjOf.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalOrderProjection/LocOProjOf.lean#L28-L35

import Mathlib
import Definitions.hex_9d.hex_49.Def_Formalism_PeriodIntegrals_LocHerm
import Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.OProj

theorem PI.LocHerm.OProj.locOProj_of (hS : SqCase) (hN : NonSqCase) : PI.LocHerm.LocOProj := by sorry
