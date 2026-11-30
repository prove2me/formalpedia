-- Prove2me | Theorems.hex_fc.hex_a0.Thm_GlobalTheory_RealZeroNearOne_le_order
-- name    : GlobalTheory.RealZeroNearOne.le_order
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T19:16:59.033934+00:00
-- url     : https://prove2.me/theorems/fca0fc58-dbd7-41dd-8c1e-dae9182075cb
-- title:
--   Real Zero Near One: le order
-- statement:
--   The Real Zero Near One construction uses the le order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OrderNeTop.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OrderNeTop.lean#L20-L26

import Mathlib
import Definitions.hex_bd.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogDerivDirichletLFunctionLocalZeroSumStatement
import Definitions.hex_17.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegReLogDerivPrincipalLFunctionLeStatement
import Definitions.hex_10.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegSumLogDerivNonneg
import Definitions.hex_e0.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrderNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.RealZeroNearOne

theorem GlobalTheory.RealZeroNearOne.le_order {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ ≠ 1) (z : ℂ) (n : ℕ)
    (hn : ∀ i < n, iteratedDeriv i (LFunction χ) z = 0) :
    n ≤ analyticOrderNatAt (LFunction χ) z := by sorry
