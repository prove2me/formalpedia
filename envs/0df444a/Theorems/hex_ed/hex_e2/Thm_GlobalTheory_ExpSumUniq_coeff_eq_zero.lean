-- Prove2me | Theorems.hex_ed.hex_e2.Thm_GlobalTheory_ExpSumUniq_coeff_eq_zero
-- name    : GlobalTheory.ExpSumUniq.coeff_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:31:59.022277+00:00
-- url     : https://prove2.me/theorems/ede2699c-0192-4db0-abed-9fc252644508
-- title:
--   Exp Sum Uniq: coeff eq zero
-- statement:
--   The Exp Sum Uniq construction uses the coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpSumCoeffEqZeroOfVanishing.lean#L109-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpSumCoeffEqZeroOfVanishing.lean#L109-L172

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpSumUniq

theorem GlobalTheory.ExpSumUniq.coeff_eq_zero : ∀ (N : ℕ) (Ξ : Type) (lam : Ξ → Fin N → ℝ) (c : Ξ → ℂ),
    Function.Injective lam → Summable c →
    (∀ t : Fin N → ℝ, ∑' ξ, c ξ * Complex.exp (2 * Real.pi * Complex.I *
      ∑ j, (lam ξ j : ℂ) * (t j : ℂ)) = 0) →
    ∀ ξ, c ξ = 0 := by sorry
