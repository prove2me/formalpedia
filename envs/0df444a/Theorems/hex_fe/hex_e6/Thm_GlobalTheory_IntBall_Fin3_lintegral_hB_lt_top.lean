-- Prove2me | Theorems.hex_fe.hex_e6.Thm_GlobalTheory_IntBall_Fin3_lintegral_hB_lt_top
-- name    : GlobalTheory.IntBall.Fin3.lintegral_hB_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:45:31.591061+00:00
-- url     : https://prove2.me/theorems/fee6e007-bdfe-55ba-a4b2-080b484a1c8e
-- title:
--   Fin3: lintegral h B lt top
-- statement:
--   The Fin3 construction uses the lintegral h B lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralCutoffGramBoundMixedBlockRankThreeLtTop.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralCutoffGramBoundMixedBlockRankThreeLtTop.lean#L72-L78

import Mathlib
import Definitions.hex_18.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatEqLowMat
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralCutoffGramBoundMixedBlockRankThreeLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD MeasureTheory GlobalTheory.IntBall
open scoped ENNReal Matrix
open GlobalTheory GlobalTheory.IntBall GlobalTheory.IntBall.Fin3

theorem GlobalTheory.IntBall.Fin3.lintegral_hB_lt_top : ∀ p0 : ℕ, (p0 = 1 ∨ p0 = 2) → ∫⁻ w : Low 3 → ℂ, hB p0 w < ⊤ := by sorry
