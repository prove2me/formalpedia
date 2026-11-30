-- Prove2me | Theorems.hex_fb.hex_dc.Thm_GlobalTheory_T_totalDegree_omAct_kron_blockDiagonal_le
-- name    : GlobalTheory.T.totalDegree_omAct_kron_blockDiagonal_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:50:57.411126+00:00
-- url     : https://prove2.me/theorems/fbdc825f-7fcd-5670-807d-2f59da70db46
-- title:
--   T: total Degree om Act kron block Diagonal le
-- statement:
--   The T construction uses the total Degree om Act kron block Diagonal le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreeOmActKronBlockDiagonalLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreeOmActKronBlockDiagonalLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeOmActKronBlockDiagonalLe
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeOmActKronBlockDiagonalLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.totalDegree_omAct_kron_blockDiagonal_le : ∀ (p q r s : ℕ) (E : Mat p q), IsKC E → ∀ (d : ℕ) (P : Pol p q r s), P.totalDegree ≤ d → (omAct p q r s (Matrix.kroneckerMap (· * ·) E (Jm r s)) P).totalDegree ≤ d := by sorry
