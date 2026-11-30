-- Prove2me | Theorems.hex_f2.hex_2c.Thm_GlobalTheory_lintegral_le_of_injects_fundamentalDomain
-- name    : GlobalTheory.lintegral_le_of_injects_fundamentalDomain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:35:40.927622+00:00
-- url     : https://prove2.me/theorems/f22cb921-2931-464c-93e4-fb86393763bf
-- title:
--   Global Theory: lintegral le of injects fundamental Domain
-- statement:
--   The Global Theory construction uses the lintegral le of injects fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicIntegralLeFundamentalDomain.lean#L13-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicIntegralLeFundamentalDomain.lean#L13-L52

import Mathlib
import Definitions.hex_80.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicIntegralLeFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory

theorem GlobalTheory.lintegral_le_of_injects_fundamentalDomain :
    ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] (F : (Fin g → ℂ) → ℝ)
      (Fd U : Set (Fin g → ℂ)), Continuous F → (∀ (l : Λ) z, F (z + l) = F z) →
      IsAddFundamentalDomain Λ Fd volume → MeasurableSet U →
      (∀ u ∈ U, ∀ v ∈ U, u - v ∈ Λ → u = v) →
      ∫⁻ w in U, ENNReal.ofReal (F w) ≤ ∫⁻ z in Fd, ENNReal.ofReal (F z) := by sorry
