-- Prove2me | Theorems.hex_dd.hex_fd.Thm_GlobalTheory_schwartz_tendsto_of_pointwise_of_uniform_bound
-- name    : GlobalTheory.schwartz_tendsto_of_pointwise_of_uniform_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:35:22.176846+00:00
-- url     : https://prove2.me/theorems/ddfd2947-487a-40e5-862a-19ea51ce5aa0
-- title:
--   Global Theory: schwartz tendsto of pointwise of uniform bound
-- statement:
--   The Global Theory construction uses the schwartz tendsto of pointwise of uniform bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTendstoOfPointwiseUniformBounds.lean#L9-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTendstoOfPointwiseUniformBounds.lean#L9-L48

import Mathlib
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_0b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTendstoOfPointwiseUniformBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
open GlobalTheory

theorem GlobalTheory.schwartz_tendsto_of_pointwise_of_uniform_bound :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (F : ℕ → SchwartzMap V ℂ) (F0 : SchwartzMap V ℂ),
    (∀ v, Tendsto (fun m => F m v) atTop (𝓝 (F0 v))) →
    (∀ k n : ℕ, ∃ C : ℝ, ∀ m v, ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (F m) v‖ ≤ C) →
    Tendsto F atTop (𝓝 F0) := by sorry
