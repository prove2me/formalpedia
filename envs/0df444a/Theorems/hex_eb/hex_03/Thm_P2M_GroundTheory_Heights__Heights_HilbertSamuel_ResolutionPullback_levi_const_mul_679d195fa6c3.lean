-- Prove2me | Theorems.hex_eb.hex_03.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_levi_const_mul_679d195fa6c3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_levi_const_mul_679d195fa6c3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:24:57.395119+00:00
-- url     : https://prove2.me/theorems/eb037965-55b6-552b-a7c9-3b36000398e0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback levi const mul 679d195fa6c3: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback levi const mul 679d195fa6c3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback levi const mul 679d195fa6c3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback levi const mul 679d195fa6c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L146-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L146-L151

import Mathlib
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b6.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionPullback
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_levi_const_mul_679d195fa6c3 {κ : Type} [Fintype κ] {f : (κ → ℂ) → ℝ} {z : κ → ℂ} (c : ℝ)
    (hf : ContDiffAt ℝ 2 f z) (w : κ → ℂ) : levi (fun y => c * f y) z w = c * levi f z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionPullback».«levi_const_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_levi_const_mul_679d195fa6c3
