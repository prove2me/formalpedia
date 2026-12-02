-- Prove2me | Theorems.hex_db.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_RatSheetCover_differentiableAt_ratMap_ddc79aefcd60
-- name    : P2M_GroundTheory_Heights__Heights_RatSheetCover_differentiableAt_ratMap_ddc79aefcd60
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:44:36.846815+00:00
-- url     : https://prove2.me/theorems/dbee13e3-4226-5d5e-802b-0e25c8e1c9bd
-- title:
--   P2 M Ground Theory Heights  Heights Rat Sheet Cover differentiable At rat Map ddc79aefcd60: P2 M Ground Theory Heights  Heights Rat Sheet Cover differentiable At rat Map ddc79aefcd60
-- statement:
--   The P2 M Ground Theory Heights  Heights Rat Sheet Cover differentiable At rat Map ddc79aefcd60 construction uses the P2 M Ground Theory Heights  Heights Rat Sheet Cover differentiable At rat Map ddc79aefcd60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PRatSheetCover.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PRatSheetCover.lean#L27-L33

import Mathlib
import Definitions.hex_ed.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StRatSheetCover
import Definitions.hex_69.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StRatFibreAvoid
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_75.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalOpenMapping
import Definitions.hex_41.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelOpenMapping
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_6d.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PRatSheetCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open GroundTheory.Heights₂.Heights.RatSheetCover
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_RatSheetCover_differentiableAt_ratMap_ddc79aefcd60 (p : Fin d → MvPolynomial (Fin n) ℂ) (q : MvPolynomial (Fin n) ℂ)
    {x : Fin n → ℂ} (hx : eval x q ≠ 0) : DifferentiableAt ℂ (RatChart.ratMap p q) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RatSheetCover».«differentiableAt_ratMap» := P2M_GroundTheory_Heights__Heights_RatSheetCover_differentiableAt_ratMap_ddc79aefcd60
