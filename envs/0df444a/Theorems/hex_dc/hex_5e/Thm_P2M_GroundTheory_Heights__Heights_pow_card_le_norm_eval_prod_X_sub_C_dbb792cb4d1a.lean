-- Prove2me | Theorems.hex_dc.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_pow_card_le_norm_eval_prod_X_sub_C_dbb792cb4d1a
-- name    : P2M_GroundTheory_Heights__Heights_pow_card_le_norm_eval_prod_X_sub_C_dbb792cb4d1a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:37:43.987859+00:00
-- url     : https://prove2.me/theorems/dc5ebacc-a6f8-54e4-a37d-6ef48ccf90ac
-- title:
--   P2 M Ground Theory Heights  Heights pow card le norm eval prod X sub C dbb792cb4d1a: P2 M Ground Theory Heights  Heights pow card le norm eval prod X sub C dbb792cb4d1a
-- statement:
--   The P2 M Ground Theory Heights  Heights pow card le norm eval prod X sub C dbb792cb4d1a construction uses the P2 M Ground Theory Heights  Heights pow card le norm eval prod X sub C dbb792cb4d1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPolySublevel.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPolySublevel.lean#L14-L26

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
import Definitions.hex_db.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPolySublevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory MvPolynomial
open scoped ENNReal
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_pow_card_le_norm_eval_prod_X_sub_C_dbb792cb4d1a (z : ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ s : Multiset ℂ, (∀ r ∈ s, c ≤ ‖z - r‖) →
      c ^ Multiset.card s ≤ ‖(s.map fun r => Polynomial.X - Polynomial.C r).prod.eval z‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«pow_card_le_norm_eval_prod_X_sub_C» := P2M_GroundTheory_Heights__Heights_pow_card_le_norm_eval_prod_X_sub_C_dbb792cb4d1a
