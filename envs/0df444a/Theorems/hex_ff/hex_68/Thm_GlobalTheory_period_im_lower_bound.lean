-- Prove2me | Theorems.hex_ff.hex_68.Thm_GlobalTheory_period_im_lower_bound
-- name    : GlobalTheory.period_im_lower_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:45:10.470591+00:00
-- url     : https://prove2.me/theorems/ff685462-b147-5430-90e2-76241b733db9
-- title:
--   Global Theory: period im lower bound
-- statement:
--   The Global Theory construction uses the period im lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImaginaryPeriodLowerBoundLog.lean#L162-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImaginaryPeriodLowerBoundLog.lean#L162-L238

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImaginaryPeriodLowerBoundLog
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor
open scoped Topology
open GlobalTheory
open GlobalTheory.UpperGrowth

theorem GlobalTheory.period_im_lower_bound : ∀ (n a d : ℕ) (τ : (Fin n → ℂ) → Fin d → Fin d → ℂ),
    DifferentiableOn ℂ τ (logDom n a) →
    (∀ s ∈ logDom n a, ∀ v : Fin d → ℝ, v ≠ 0 → 0 < (∑ i, ∑ j, (v i : ℂ) * τ s i j * (v j : ℂ)).im) →
    ∃ (c : ℝ) (k : ℕ), 0 < c ∧ ∀ s ∈ logDom n a, ‖logExp a s‖ ≤ 1 / 2 → ∀ v : Fin d → ℝ,
      c * ‖v‖ ^ 2 ≤ (1 + ‖s‖) ^ k * (∑ i, ∑ j, (v i : ℂ) * τ s i j * (v j : ℂ)).im := by sorry
