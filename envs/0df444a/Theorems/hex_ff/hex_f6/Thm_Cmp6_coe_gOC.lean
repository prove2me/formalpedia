-- Prove2me | Theorems.hex_ff.hex_f6.Thm_Cmp6_coe_gOC
-- name    : Cmp6.coe_gOC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:08:34.411353+00:00
-- url     : https://prove2.me/theorems/fff6ecd4-f3fb-5d22-aa0e-ea81e646ba89
-- title:
--   Cmp6: coe g OC
-- statement:
--   The Cmp6 construction uses the coe g OC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/AinfAlgebraMaps/CAAlgebraMapGOC.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/AinfAlgebraMaps/CAAlgebraMapGOC.lean#L23-L25

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_53.hex_fe.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfAlgebraMaps_CAAlgebraMapGOC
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
open Formalism.BasicNotions.Loc (GQ)
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.coe_gOC (g : GQ l) (x : OC l) :
    ((gOC l g x : OC l) : ℂ_[l]) = galCp (Formalism.Per6.toBot g) (x : ℂ_[l]) := by sorry
