-- Prove2me | Theorems.hex_fb.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_measurePreserving_mulVec_949cd03d64a4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_measurePreserving_mulVec_949cd03d64a4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:20:08.79379+00:00
-- url     : https://prove2.me/theorems/fbf14461-c8e6-4341-8ee1-39079cc5b3fa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound measure Preserving mul Vec 949cd03d64a4: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound measure Preservin
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound measure Preserving mul Vec 949cd03d64a4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound measure Preserving mul Vec 949cd03d64a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartBergmanBound.lean#L82-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartBergmanBound.lean#L82-L94

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_4b.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartBergman
import Definitions.hex_9a.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexTaylor
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_05.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartBergmanBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Asymptotics ReciprocityTheory.AnForm Matrix
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartBergmanBound

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_measurePreserving_mulVec_949cd03d64a4 {D : ℕ} {N : Matrix (Fin D) (Fin D) ℂ}
    (hN : Complex.normSq N.det = 1) :
    MeasurePreserving (fun w : Fin D → ℂ => N *ᵥ w) volume volume := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartBergmanBound».«measurePreserving_mulVec» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_measurePreserving_mulVec_949cd03d64a4
