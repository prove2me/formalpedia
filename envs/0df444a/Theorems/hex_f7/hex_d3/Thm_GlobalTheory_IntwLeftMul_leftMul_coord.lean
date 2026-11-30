-- Prove2me | Theorems.hex_f7.hex_d3.Thm_GlobalTheory_IntwLeftMul_leftMul_coord
-- name    : GlobalTheory.IntwLeftMul.leftMul_coord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:43:03.412538+00:00
-- url     : https://prove2.me/theorems/f7d30c09-2c9c-4fd8-a182-bab05d66b77c
-- title:
--   Intw Left Mul: left Mul coord
-- statement:
--   The Intw Left Mul construction uses the left Mul coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerMatrixCoefficients.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerMatrixCoefficients.lean#L7-L15

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_00.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMatrixCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.IntwLeftMul

theorem GlobalTheory.IntwLeftMul.leftMul_coord {G : Type} {m : ℕ} (A : G → Matrix (Fin m) (Fin m) ℂ) (k : G)
    (v : EuclideanSpace ℂ (Fin (m * m))) (i j : Fin m) :
    (leftMul A k v) (finProdFinEquiv (i, j)) = ∑ l, A k i l * v (finProdFinEquiv (l, j)) := by sorry
