-- Prove2me | Theorems.hex_e7.hex_01.Thm_GlobalTheory_l2_opNorm_gram_exp_sub_sub_le
-- name    : GlobalTheory.l2_opNorm_gram_exp_sub_sub_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:18:03.099579+00:00
-- url     : https://prove2.me/theorems/e7017ae0-a2da-4399-ac76-73c4d9166f08
-- title:
--   Global Theory: l2 op Norm gram exp sub sub le
-- statement:
--   The Global Theory construction uses the l2 op Norm gram exp sub sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L446-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L446-L485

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

theorem GlobalTheory.l2_opNorm_gram_exp_sub_sub_le {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    {u : Matrix n n ℂ} {ρ : ℝ} (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ 1 / 10) :
    ‖(exp u)ᵀ * diagonal j * (exp u).map star - diagonal j -
      (uᵀ * diagonal j + diagonal j * u.map star)‖ ≤ 2.2 * ρ ^ 2 := by sorry
