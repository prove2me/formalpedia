-- Prove2me | Theorems.hex_e7.hex_a1.Thm_GlobalTheory_T_inertia_congruenceFiltration_finite_tower_bound
-- name    : GlobalTheory.T.inertia_congruenceFiltration_finite_tower_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:07:30.21162+00:00
-- url     : https://prove2.me/theorems/e7a1f805-502b-539e-8a70-279aab690ece
-- title:
--   T: inertia congruence Filtration finite tower bound
-- statement:
--   The T construction uses the inertia congruence Filtration finite tower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCongruenceFiltrationFiniteTowerBoundStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCongruenceFiltrationFiniteTowerBoundStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCongruenceFiltrationFiniteTowerBound
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCongruenceFiltrationFiniteTowerBoundStatement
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

theorem GlobalTheory.T.inertia_congruenceFiltration_finite_tower_bound : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (p E T : ℕ) (G : ℕ → Subgroup (L ≃ₐ[K] L)), p.Prime → 0 < E → OrdIs L p E → AxIn K L p → Antitone G → G 0 ≤ lowerRamificationGroup K L 0 → ¬ G 0 ≤ G 1 → (∀ σ ∈ G 0, σ ^ p ∈ G 1) → (∀ j, j + 1 ≤ 2 * T + 8 → ∀ σ ∈ G 0, σ ^ p ∈ G (j + 1) → σ ∈ G j) → (∀ k ≤ 2 * T, Detects p 8 (G k) (G (k + 8))) → 2 ^ T * Nat.card ↥(G 0) < E := by sorry
