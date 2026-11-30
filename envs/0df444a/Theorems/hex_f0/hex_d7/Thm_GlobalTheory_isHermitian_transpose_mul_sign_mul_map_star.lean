-- Prove2me | Theorems.hex_f0.hex_d7.Thm_GlobalTheory_isHermitian_transpose_mul_sign_mul_map_star
-- name    : GlobalTheory.isHermitian_transpose_mul_sign_mul_map_star
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:17:54.641797+00:00
-- url     : https://prove2.me/theorems/f0d77127-7360-4830-9603-54ce3cea39ba
-- title:
--   Global Theory: is Hermitian transpose mul sign mul map star
-- statement:
--   The Global Theory construction uses the is Hermitian transpose mul sign mul map star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L436-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L436-L444

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
open NormedSpace
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [Fintype m] [DecidableEq m]

theorem GlobalTheory.isHermitian_transpose_mul_sign_mul_map_star {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    (g : Matrix n m ℂ) : (gᵀ * diagonal j * g.map star).IsHermitian := by sorry
