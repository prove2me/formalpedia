-- Prove2me | Theorems.hex_ed.hex_21.Thm_PositivityTheory_Rg_Sw_Glob_Gen2H_block_lower_right_mul_block_matrix
-- name    : PositivityTheory.Rg.Sw.Glob.Gen2H.block_lower_right_mul_block_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:19:25.231172+00:00
-- url     : https://prove2.me/theorems/ed212891-3eb7-50af-9ff2-c8710be665ad
-- title:
--   Gen2 H: block lower right mul block matrix
-- statement:
--   The Gen2 H construction uses the block lower right mul block matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/BlockLowerRightMulBlockMatrix.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/BlockLowerRightMulBlockMatrix.lean#L19-L26

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
import Definitions.hex_2a.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_BlockLowerRightMulBlockMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.StdUnn
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Gen2H
variable {R : Type} [CommRing R] {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.Gen2H.block_lower_right_mul_block_matrix (M : Matrix (Fin (n + n)) (Fin (n + n)) R) (P Q S T : Matrix (Fin n) (Fin n) R) :
    blkDm (M * blk4 P Q S T) =
      (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ * Q +
        (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ * T := by sorry
