-- Prove2me | Theorems.hex_e6.hex_db.Thm_GlobalTheory_FockLevelDim_fg_of_compact
-- name    : GlobalTheory.FockLevelDim.fg_of_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:58:40.077868+00:00
-- url     : https://prove2.me/theorems/e6dbdc87-4e70-5411-aab5-ab97087b828d
-- title:
--   Fock Level Dim: fg of compact
-- statement:
--   The Fock Level Dim construction uses the fg of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDimensionalThetaFunctionsLevelFockDegree.lean#L64-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDimensionalThetaFunctionsLevelFockDegree.lean#L64-L88

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousIsotropicSandwichMeanTranslation
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDimensionalThetaFunctionsLevelFockDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FockLevelDim
open Complex
open scoped Real Topology

theorem GlobalTheory.FockLevelDim.fg_of_compact {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (V : Submodule ℂ (G → ℂ)) {K N : Set G} (hK : IsCompact K) (hN : N ∈ 𝓝 (0 : G))
    (hb : ∀ f ∈ V, ∃ C, ∀ x, ‖f x‖ ≤ C) (hk : ∀ x, ∃ k ∈ K, ∀ f ∈ V, ‖f x‖ = ‖f k‖)
    (hs : ∀ f ∈ V, ∀ C, (∀ x, ‖f x‖ ≤ C) → ∀ w, f w = 0 → ∀ n ∈ N, ‖f (w + n)‖ ≤ C / 2) : V.FG := by sorry
