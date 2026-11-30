-- Prove2me | Theorems.hex_f7.hex_37.Thm_GlobalTheory_T_posDef_uniform_bounds_near_point
-- name    : GlobalTheory.T.posDef_uniform_bounds_near_point
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:33:11.734399+00:00
-- url     : https://prove2.me/theorems/f7378a19-ef5b-485a-b453-10f4432bfd2f
-- title:
--   T: pos Def uniform bounds near point
-- statement:
--   The T construction uses the pos Def uniform bounds near point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefUniformBoundsNearPointStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefUniformBoundsNearPointStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefUniformBoundsNearPoint
import Mathlib
import Definitions.hex_c3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefUniformBoundsNearPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Topology ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.posDef_uniform_bounds_near_point : ∀ (Y : Type) [TopologicalSpace Y] (n : Type) [Fintype n] (K : Y → Matrix n n ℂ) (y₀ : Y), ContinuousAt K y₀ → (K y₀).PosDef → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ y in 𝓝 y₀, ∀ u : n → ℂ, c * ‖u‖ ^ 2 ≤ (star u ⬝ᵥ K y *ᵥ u).re ∧ (star u ⬝ᵥ K y *ᵥ u).re ≤ C * ‖u‖ ^ 2 := by sorry
