-- Prove2me | Theorems.hex_ef.hex_96.Thm_GlobalTheory_polAV_isAmpleLB
-- name    : GlobalTheory.polAV_isAmpleLB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:30:27.921949+00:00
-- url     : https://prove2.me/theorems/ef967be4-44cf-52fe-aec0-d737d4378154
-- title:
--   Global Theory: pol AV is Ample LB
-- statement:
--   The Global Theory construction uses the pol AV is Ample LB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsAmpleLBOfRelAmpleOfIsAffine.lean#L258-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsAmpleLBOfRelAmpleOfIsAffine.lean#L258-L260

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}}
variable {L M : LB X}

theorem GlobalTheory.polAV_isAmpleLB {S : Scheme.{0}} (P : PolAV S) (U : S.Opens) (hU : IsAffineOpen U) :
    IsAmpleLB (P.L.pull (P.A.hom ⁻¹ᵁ U).ι) := by sorry
