-- Prove2me | Theorems.hex_fc.hex_1a.Thm_GlobalTheory_UnIntApprox_exists_unitary_mul_integral
-- name    : GlobalTheory.UnIntApprox.exists_unitary_mul_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:11:54.773287+00:00
-- url     : https://prove2.me/theorems/fc1a4021-e90a-5d64-8f8e-3b9a45059c08
-- title:
--   Un Int Approx: exists unitary mul integral
-- statement:
--   The Un Int Approx construction uses the exists unitary mul integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryMulIntegralAtSplitPrime.lean#L61-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryMulIntegralAtSplitPrime.lean#L61-L114

import Mathlib
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_96.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMulIntegralAtSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped BigOperators
open GlobalTheory GlobalTheory.UnIntApprox
open Filter Topology

theorem GlobalTheory.UnIntApprox.exists_unitary_mul_integral :
    ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* K) (n : Type) [Fintype n] [DecidableEq n] (𝔭 : HeightOneSpectrum (𝓞 K)) (α β : 𝓞 K), (∀ x, σ (σ x) = x) → α ∈ 𝔭.asIdeal → β ∉ 𝔭.asIdeal → (β : K) = σ α → ∀ g : Matrix n n K, IsUnit g.det → ∃ u : Matrix n n K, (u.map σ)ᵀ * u = 1 ∧ ∃ t : 𝓞 K, t ∉ 𝔭.asIdeal ∧ (∀ i j, (t : K) * (g⁻¹ * u) i j ∈ (algebraMap (𝓞 K) K).range) ∧ ∀ i j, (t : K) * (u⁻¹ * g) i j ∈ (algebraMap (𝓞 K) K).range := by sorry
