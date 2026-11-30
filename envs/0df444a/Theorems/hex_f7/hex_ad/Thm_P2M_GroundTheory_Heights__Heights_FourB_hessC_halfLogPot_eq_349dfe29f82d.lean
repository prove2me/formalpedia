-- Prove2me | Theorems.hex_f7.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_FourB_hessC_halfLogPot_eq_349dfe29f82d
-- name    : P2M_GroundTheory_Heights__Heights_FourB_hessC_halfLogPot_eq_349dfe29f82d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:16:58.318137+00:00
-- url     : https://prove2.me/theorems/f7ad016b-8d23-5947-ab76-0a1370117558
-- title:
--   P2 M Ground Theory Heights  Heights Four B hess C half Log Pot eq 349dfe29f82d: P2 M Ground Theory Heights  Heights Four B hess C half Log Pot eq 349dfe29f82d
-- statement:
--   The P2 M Ground Theory Heights  Heights Four B hess C half Log Pot eq 349dfe29f82d construction uses the P2 M Ground Theory Heights  Heights Four B hess C half Log Pot eq 349dfe29f82d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/PFubiniStudyChartDensity.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/PFubiniStudyChartDensity.lean#L12-L21

import Mathlib
import Definitions.hex_df.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsFSDensity
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CP
open scoped Matrix

theorem P2M_GroundTheory_Heights__Heights_FourB_hessC_halfLogPot_eq_349dfe29f82d (N : ℕ) (z : Fin N → ℂ) :
    hessC (fun y : Fin N → ℂ => (1 / 2) * Real.log (1 + ∑ i, ‖y i‖ ^ 2)) z =
      (Real.pi : ℂ) • chernCoeff 0 z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FourB».«hessC_halfLogPot_eq» := P2M_GroundTheory_Heights__Heights_FourB_hessC_halfLogPot_eq_349dfe29f82d
