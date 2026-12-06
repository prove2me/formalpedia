-- Prove2me | Theorems.hex_dd.hex_0c.Thm_Cmp6_cA_apply
-- name    : Cmp6.cA_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:54:39.842301+00:00
-- url     : https://prove2.me/theorems/dd0cc6d0-ef85-5124-81a8-3ecfe7e897f7
-- title:
--   Cmp6: c A apply
-- statement:
--   The Cmp6 construction uses the c A apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/GammaEqDpow.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/GammaEqDpow.lean#L73-L74

import Mathlib
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.cA_apply (x : Reformulated.AutPerF.Acris l (OC l)) :
    cA l x = acrisNHom l (Reformulated.AutPerF.Acris.map l (e l).toRingHom x) := by sorry
