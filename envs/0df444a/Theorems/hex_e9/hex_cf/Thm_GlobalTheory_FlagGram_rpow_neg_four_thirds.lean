-- Prove2me | Theorems.hex_e9.hex_cf.Thm_GlobalTheory_FlagGram_rpow_neg_four_thirds
-- name    : GlobalTheory.FlagGram.rpow_neg_four_thirds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T02:42:28.495386+00:00
-- url     : https://prove2.me/theorems/e9cfbeaa-8132-556b-86c2-1614fd4db07b
-- title:
--   Flag Gram: rpow neg four thirds
-- statement:
--   The Flag Gram construction uses the rpow neg four thirds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagGramDensityInequalityComplex.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagGramDensityInequalityComplex.lean#L11-L13

import Mathlib
import Definitions.hex_18.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatEqLowMat
import Definitions.hex_68.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagGramDensityInequalityComplex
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
open GlobalTheory GlobalTheory.FlagGram

theorem GlobalTheory.FlagGram.rpow_neg_four_thirds (t : ℝ) (ht : 0 ≤ t) :
    t ^ (-(4/3:ℝ)) = ((t ^ (1/3:ℝ)) ^ 4)⁻¹ := by sorry
