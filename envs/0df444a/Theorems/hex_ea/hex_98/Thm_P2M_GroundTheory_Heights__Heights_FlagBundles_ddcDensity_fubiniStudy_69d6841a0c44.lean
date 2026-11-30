-- Prove2me | Theorems.hex_ea.hex_98.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_ddcDensity_fubiniStudy_69d6841a0c44
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_ddcDensity_fubiniStudy_69d6841a0c44
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:43:12.082568+00:00
-- url     : https://prove2.me/theorems/ea98f981-d544-53f5-a90d-e500d2134323
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles ddc Density fubini Study 69d6841a0c44: P2 M Ground Theory Heights  Heights Flag Bundles ddc Density fubini Study 69d6841a0c44
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles ddc Density fubini Study 69d6841a0c44 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles ddc Density fubini Study 69d6841a0c44 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PCompactPairCurveForm.lean#L57-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PCompactPairCurveForm.lean#L57-L111

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_e2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PCompactPairCurveForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory
open scoped ComplexConjugate

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_ddcDensity_fubiniStudy_69d6841a0c44 (z : ℂ) :
    ddcDensity (fun w => (1 / 2) * Real.log (1 + ‖w‖ ^ 2)) z =
      Real.pi⁻¹ / (1 + ‖z‖ ^ 2) ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«ddcDensity_fubiniStudy» := P2M_GroundTheory_Heights__Heights_FlagBundles_ddcDensity_fubiniStudy_69d6841a0c44
