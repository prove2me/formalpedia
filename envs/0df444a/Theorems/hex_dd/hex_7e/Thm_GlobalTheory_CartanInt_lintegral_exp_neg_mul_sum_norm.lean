-- Prove2me | Theorems.hex_dd.hex_7e.Thm_GlobalTheory_CartanInt_lintegral_exp_neg_mul_sum_norm
-- name    : GlobalTheory.CartanInt.lintegral_exp_neg_mul_sum_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:35:47.574333+00:00
-- url     : https://prove2.me/theorems/dd7e7e43-d1a1-5b10-a5d6-35c571577dbd
-- title:
--   Cartan Int: lintegral exp neg mul sum norm
-- statement:
--   The Cartan Int construction uses the lintegral exp neg mul sum norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralExpNegMulSumNorm.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralExpNegMulSumNorm.lean#L18-L47

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_dc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralExpNegMulSumNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
open GlobalTheory GlobalTheory.CartanInt

theorem GlobalTheory.CartanInt.lintegral_exp_neg_mul_sum_norm (p q : ℕ) (b : ℝ) (hb : 0 < b) :
    ∫⁻ B : Fin p → Fin q → ℂ, ENNReal.ofReal (Real.exp (-(b * ∑ i, ∑ j, ‖B i j‖))) =
      ENNReal.ofReal ((2 * Real.pi / b ^ 2) ^ (p * q)) := by sorry
