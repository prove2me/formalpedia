-- Prove2me | Theorems.hex_df.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_padicValRat_nonneg_of_mem_155d10bf037c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_padicValRat_nonneg_of_mem_155d10bf037c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:23:34.19592+00:00
-- url     : https://prove2.me/theorems/df368995-dcb6-5430-adf6-74d464047dd8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral padic Val Rat nonneg of mem 155d10bf037c: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral padic Val Rat
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral padic Val Rat nonneg of mem 155d10bf037c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral padic Val Rat nonneg of mem 155d10bf037c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomNormPIntegral.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomNormPIntegral.lean#L14-L18

import Mathlib
import Definitions.hex_30.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomNormPIntegral
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Definitions.hex_3a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomNormPIntegral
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomNormPIntegral

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_padicValRat_nonneg_of_mem_155d10bf037c {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hq : q ∈ (Rat.padicValuation p).valuationSubring) : 0 ≤ padicValRat p q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomNormPIntegral».«padicValRat_nonneg_of_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_padicValRat_nonneg_of_mem_155d10bf037c
