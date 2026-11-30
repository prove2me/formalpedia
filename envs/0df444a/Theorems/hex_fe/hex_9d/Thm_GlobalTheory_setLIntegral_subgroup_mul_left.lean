-- Prove2me | Theorems.hex_fe.hex_9d.Thm_GlobalTheory_setLIntegral_subgroup_mul_left
-- name    : GlobalTheory.setLIntegral_subgroup_mul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:08:26.816658+00:00
-- url     : https://prove2.me/theorems/fe9d7127-424a-4cf4-9f8e-612d4de460bf
-- title:
--   Global Theory: set LIntegral subgroup mul left
-- statement:
--   The Global Theory construction uses the set LIntegral subgroup mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumSetIntegralEqZeroOfStabilizer.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumSetIntegralEqZeroOfStabilizer.lean#L20-L28

import Mathlib
import Definitions.hex_06.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumSetIntegralEqZeroOfStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MulAction
open scoped Pointwise ENNReal
open GlobalTheory
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]

theorem GlobalTheory.setLIntegral_subgroup_mul_left (ν : Measure G) [ν.IsMulLeftInvariant] {Λ : Subgroup G}
    (c : Λ) (f : G → ℝ≥0∞) (s : Set G) :
    ∫⁻ g in s, f ((c : G) * g) ∂ν = ∫⁻ g in c • s, f g ∂ν := by sorry
