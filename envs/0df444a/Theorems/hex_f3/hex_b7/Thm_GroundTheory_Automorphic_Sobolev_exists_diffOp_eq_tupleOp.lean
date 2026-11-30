-- Prove2me | Theorems.hex_f3.hex_b7.Thm_GroundTheory_Automorphic_Sobolev_exists_diffOp_eq_tupleOp
-- name    : GroundTheory.Automorphic.Sobolev.exists_diffOp_eq_tupleOp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:44:32.493589+00:00
-- url     : https://prove2.me/theorems/f3b792e9-7e6c-5214-a4ac-6af188b0f828
-- title:
--   Sobolev: exists diff Op eq tuple Op
-- statement:
--   The Sobolev construction uses the exists diff Op eq tuple Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L342-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L342-L405

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.exists_diffOp_eq_tupleOp {Ω : Set 𝔼} (m : ℕ) (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ)
    (ha : ∀ k J, AnalyticOnNhd ℝ (a k J) Ω) :
    ∃ (A : Finset (Fin n → ℕ)) (b : (Fin n → ℕ) → 𝔼 → ℂ), (∀ α ∈ A, mabs α ≤ m) ∧
      (∀ α ∈ A, AnalyticOnNhd ℝ (b α) Ω) ∧
      (∀ x ξ : 𝔼, prinSymbol A b m x ξ = tupleSymbol m a x ξ) ∧
      ∀ u : 𝔼 → ℂ, ContDiff ℝ ∞ u → ∀ x, diffOp A b u x = tupleOp m a u x := by sorry
