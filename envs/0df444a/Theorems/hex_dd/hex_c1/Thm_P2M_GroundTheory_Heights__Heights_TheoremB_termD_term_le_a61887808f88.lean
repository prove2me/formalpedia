-- Prove2me | Theorems.hex_dd.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_termD_term_le_a61887808f88
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_termD_term_le_a61887808f88
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:55:20.073496+00:00
-- url     : https://prove2.me/theorems/ddc161fd-b058-5c25-963e-cb0e79d181da
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B term D term le a61887808f88: P2 M Ground Theory Heights  Heights Theorem B term D term le a61887808f88
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B term D term le a61887808f88 construction uses the P2 M Ground Theory Heights  Heights Theorem B term D term le a61887808f88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTermD.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTermD.lean#L11-L18

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_9d.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTermD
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open Finset Filter Topology

theorem P2M_GroundTheory_Heights__Heights_TheoremB_termD_term_le_a61887808f88 {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) * Real.log p / ((p : ℝ) ^ 2 - 1) ≤ 2 * (Real.log p / p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«termD_term_le» := P2M_GroundTheory_Heights__Heights_TheoremB_termD_term_le_a61887808f88
