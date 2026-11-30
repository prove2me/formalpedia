-- Prove2me | Theorems.hex_f4.hex_26.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_analyticAt_of_sep_f20461e687ea
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_analyticAt_of_sep_f20461e687ea
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:29:27.587305+00:00
-- url     : https://prove2.me/theorems/f426b5b9-9811-5e16-b251-0383064a5d56
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Loc Unif Analytic Proof analytic At of sep f20461e687ea: P2 M Ground Theory Heights  Heights Effective HS Loc Unif Analytic Proof analytic At of sep f2
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Loc Unif Analytic Proof analytic At of sep f20461e687ea construction uses the P2 M Ground Theory Heights  Heights Effective HS Loc Unif Analytic Proof analytic At of sep f20461e687ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocUnifAnalytic.lean#L132-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocUnifAnalytic.lean#L132-L196

import Mathlib
import Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
import Definitions.hex_5d.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocUnifAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology Complex MeasureTheory Metric
open scoped Real
open GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_analyticAt_of_sep_f20461e687ea {D : ℕ} (g : (Fin D → ℂ) → ℂ) (c : Fin D → ℂ) {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn g {w | ∀ j, ‖w j - c j‖ ≤ r})
    (hd : ∀ w ∈ {w : Fin D → ℂ | ∀ j, ‖w j - c j‖ ≤ r}, ∀ j,
      DifferentiableAt ℂ (fun t => g (Function.update w j t)) (w j)) :
    AnalyticAt ℂ g c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«LocUnifAnalyticProof».«analyticAt_of_sep» := P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_analyticAt_of_sep_f20461e687ea
