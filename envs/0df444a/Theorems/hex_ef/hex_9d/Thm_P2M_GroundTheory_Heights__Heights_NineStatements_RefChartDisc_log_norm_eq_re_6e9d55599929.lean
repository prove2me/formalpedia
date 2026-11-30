-- Prove2me | Theorems.hex_ef.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_log_norm_eq_re_6e9d55599929
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_log_norm_eq_re_6e9d55599929
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:37:01.001716+00:00
-- url     : https://prove2.me/theorems/ef9d21d7-c153-5f9a-9673-e246b4e50d25
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Ref Chart Disc log norm eq re 6e9d55599929: P2 M Ground Theory Heights  Heights Nine Statements Ref Chart Disc log norm eq re 6e9d55599929
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Ref Chart Disc log norm eq re 6e9d55599929 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Ref Chart Disc log norm eq re 6e9d55599929 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PRefChartDisc.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PRefChartDisc.lean#L13-L23

import Mathlib
import Definitions.hex_5f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StRefChartDisc
import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_b0.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRefChartDisc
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm.M (IsCompatChart FinHolAtlas)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_log_norm_eq_re_6e9d55599929 {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (h0 : F 0 ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), Real.log ‖F s‖ = (L s).re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«RefChartDisc».«log_norm_eq_re» := P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_log_norm_eq_re_6e9d55599929
