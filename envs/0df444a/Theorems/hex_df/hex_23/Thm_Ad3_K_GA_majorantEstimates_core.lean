-- Prove2me | Theorems.hex_df.hex_23.Thm_Ad3_K_GA_majorantEstimates_core
-- name    : Ad3.K.GA.majorantEstimates.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:47.05442+00:00
-- url     : https://prove2.me/theorems/df233a3c-5711-5edc-a0ae-950bb1278e2e
-- title:
--   majorant Estimates: core
-- statement:
--   The majorant Estimates construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L159-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L159-L260

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_e8.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeriesStatement
import Definitions.hex_ba.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactColumnsNormLowerBoundStatement
import Definitions.hex_67.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBoundStatement
import Definitions.hex_96.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientEqOfBottomRowDetAltBis
import Definitions.hex_ad.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReductionAltBis
import Definitions.hex_9e.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfIntegralFiniteAdeleStatement
import Definitions.hex_09.hex_dc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_OrderedCechToCatCochainsOneApplyValueAtSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing
open Ad3 Ad3.K Ad3.K.GA
variable {K : Type} [Field K] [NumberField K]
local notation "M3A" => Matrix (Fin 3) (Fin 3) 𝔸[K]
open Ad3.K.GA.majorantEstimates
local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

theorem Ad3.K.GA.majorantEstimates.core (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] (w : InfinitePlace K)
    {Ω : Set 𝔸f} (hΩ : IsCompact Ω) {C : Set (G3K K)} (hC : IsCompact C)
    {Φ0 Φ1 Ψ : G3K K → 𝔸[K]} (h0 : Continuous Φ0) (h1 : Continuous Φ1) (hΨ : Continuous Ψ)
    (T : ℕ) (Cg K0 : ℝ) (hK0 : 0 ≤ K0) :
    ∃ M : ℕ, 0 < M ∧ ∃ KK : ℝ, ∀ (X : ℝ) (u v : (𝔸[K])ˣ), ∀ m ∈ C, ∀ (x0 x1 y : K) (z : Fin 3 → K),
      algebraMap K 𝔸[K] x0 = v * Φ0 m → algebraMap K 𝔸[K] x1 = v * Φ1 m →
      algebraMap K 𝔸[K] y = u * v ^ 2 * Ψ m → (∀ i, z i = 0 ∨ z i = x0 ∨ z i = x1) →
      ((IdeleGroup.ideleModule K u : ℝ) * IdeleGroup.ideleModule K v)⁻¹ ≤
        K0 * Reduction.adelicNorm (Reduction.ratVec z : Fin 3 → 𝔸[K]) →
      X ≤ Cg / ((IdeleGroup.ideleModule K u : ℝ) * IdeleGroup.ideleModule K v) ^ T /
        ((1 + ‖(u : 𝔸[K]).1 w‖) * (1 + ‖(v : 𝔸[K]).1 w‖)) ^ (3 * (2 * T + 5)) →
      (X ≠ 0 → (u : 𝔸[K]).2 ∈ Ω ∧ (v : 𝔸[K]).2 ∈ Ω) →
      X ≤ KK * F w M (x0, x1, y) := by sorry
