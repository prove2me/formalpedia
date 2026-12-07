-- Prove2me | Theorems.hex_e2.hex_92.Thm_GlobalTheory_T_ramificationJumpSum_pow_growth
-- name    : GlobalTheory.T.ramificationJumpSum_pow_growth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:10:11.695921+00:00
-- url     : https://prove2.me/theorems/e292e18c-733f-5ccc-a5bd-cbc73d0c989c
-- title:
--   T: ramification Jump Sum pow growth
-- statement:
--   The T construction uses the ramification Jump Sum pow growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumPowGrowthStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumPowGrowthStatement.lean#L6-L7

import Mathlib
import Definitions.hex_14.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumPowGrowth
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_30.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumPowGrowthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ramificationJumpSum_pow_growth : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (p E : ℕ) (A B C : Subgroup (L ≃ₐ[K] L)), A ≤ lowerRamificationGroup K L 0 → OrdIs L p E → (∀ σ ∈ A, ∀ τ ∈ A, σ * τ * σ⁻¹ * τ⁻¹ ∈ C) → (∀ σ ∈ A, σ ^ p ∈ C → σ ∈ B) → min (2 * jumpSum (wild K L) A B) (jumpSum (wild K L) A B + E) ≤ jumpSum (wild K L) A C := by sorry
