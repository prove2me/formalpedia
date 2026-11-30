-- Prove2me | Theorems.hex_f9.hex_18.Thm_GlobalTheory_IntBall_ColGramPos_colGram_blkW_pos
-- name    : GlobalTheory.IntBall.ColGramPos.colGram_blkW_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T02:45:26.35749+00:00
-- url     : https://prove2.me/theorems/f9183571-6694-4761-90b9-9152da2f6039
-- title:
--   Col Gram Pos: col Gram blk W pos
-- statement:
--   The Col Gram Pos construction uses the col Gram blk W pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnGramDeterminantDiagonalBlockUnitLowerPos.lean#L34-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnGramDeterminantDiagonalBlockUnitLowerPos.lean#L34-L62

import Mathlib
import Definitions.hex_18.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatEqLowMat
import Definitions.hex_96.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnGramDeterminantDiagonalBlockUnitLowerPos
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
open GlobalTheory GlobalTheory.IntBall GlobalTheory.IntBall.ColGramPos
open scoped ComplexOrder

theorem GlobalTheory.IntBall.ColGramPos.colGram_blkW_pos : ∀ (r p0 : ℕ) (w : Low r → ℂ) (k : Fin (r - 1 + 1)), 0 < colGram (blkW p0 w) k := by sorry
