-- Prove2me | Theorems.hex_ee.hex_69.Thm_GlobalTheory_LambdaValuationPowers_sum_mul_coPtSb_eq_sum_inv
-- name    : GlobalTheory.LambdaValuationPowers.sum_mul_coPtSb_eq_sum_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:57:04.189371+00:00
-- url     : https://prove2.me/theorems/ee6961cd-dd59-46d7-88c4-8a5d8bcf3460
-- title:
--   Lambda Valuation Powers: sum mul co Pt Sb eq sum inv
-- statement:
--   The Lambda Valuation Powers construction uses the sum mul co Pt Sb eq sum inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SumMulCoPtSbEqSumInv.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SumMulCoPtSbEqSumInv.lean#L56-L64

import Mathlib
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_27.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SumMulCoPtSbEqSumInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers
variable {K : Type*} [Field K] [CharZero K]
omit [CharZero K]

theorem GlobalTheory.LambdaValuationPowers.sum_mul_coPtSb_eq_sum_inv (N p m k : ℕ) [NeZero N] (ψ : DirichletCharacter K (p ^ m)) (χ : DirichletCharacter K N)
    (c d x : ℤ) (s : ℕ) :
    ∑ δ : (ZMod N)ˣ, χ (δ : ZMod N) * coPtSb N p m k ψ c d (x * ((δ : ZMod N).val : ℤ)) ((δ : ZMod N).val : ℤ) s =
      ∑ δ : (ZMod N)ˣ, χ⁻¹ (δ : ZMod N) *
        coPtSb N p m k ψ c d (x * (((δ⁻¹ : (ZMod N)ˣ) : ZMod N).val : ℤ)) (((δ⁻¹ : (ZMod N)ˣ) : ZMod N).val : ℤ) s := by sorry
