-- Prove2me | Theorems.hex_ed.hex_69.Thm_Ad3_K_GA_majorantEstimates_algV
-- name    : Ad3.K.GA.majorantEstimates.algV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:58.739523+00:00
-- url     : https://prove2.me/theorems/ed69aac6-96f0-55bf-828f-a16bc1bab6d0
-- title:
--   majorant Estimates: alg V
-- statement:
--   The majorant Estimates construction uses the alg V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L417-L493
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L417-L493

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

theorem Ad3.K.GA.majorantEstimates.algV (γ : GL (Fin 2) K) {m β : G3K K} (hβ : β ∈ (Reduction.adelicBorel : Subgroup (G3K K)))
    (e : diaK (e2 K γ * sw K) * m = β) (t1 t2 t3 : (𝔸[K])ˣ) (h1 : (β : M3A) 0 0 = t1) (h2 : (β : M3A) 1 1 = t2)
    (h3 : (β : M3A) 2 2 = t3) :
    algebraMap K 𝔸[K] ((γ : Matrix (Fin 2) (Fin 2) K) 1 0 / (γ : Matrix (Fin 2) (Fin 2) K).det) =
        ((t1 * t2⁻¹ : (𝔸[K])ˣ) : 𝔸[K]) * (-(m : M3A) 2 1 * ((m⁻¹ : G3K K) : M3A) 0 1) ∧
      algebraMap K 𝔸[K] ((γ : Matrix (Fin 2) (Fin 2) K) 1 1 / (γ : Matrix (Fin 2) (Fin 2) K).det) =
        ((t1 * t2⁻¹ : (𝔸[K])ˣ) : 𝔸[K]) * ((m : M3A) 0 1 * ((m⁻¹ : G3K K) : M3A) 0 1) ∧
      algebraMap K 𝔸[K] ((γ : Matrix (Fin 2) (Fin 2) K).det)⁻¹ =
        ((t2 * t3⁻¹ : (𝔸[K])ˣ) : 𝔸[K]) * ((t1 * t2⁻¹ : (𝔸[K])ˣ) : 𝔸[K]) ^ 2 *
          (-(m : M3A).det * ((m⁻¹ : G3K K) : M3A) 0 1 ^ 3) ∧
      (m : M3A) 0 0 = 0 ∧ (m : M3A) 1 0 = t1 ∧ (m : M3A) 2 0 = 0 ∧
      algebraMap K 𝔸[K] ((γ : Matrix (Fin 2) (Fin 2) K) 1 0) * (m : M3A) 0 1 +
        algebraMap K 𝔸[K] ((γ : Matrix (Fin 2) (Fin 2) K) 1 1) * (m : M3A) 2 1 = 0 ∧
      algebraMap K 𝔸[K] ((γ : Matrix (Fin 2) (Fin 2) K) 1 0) * (m : M3A) 0 2 +
        algebraMap K 𝔸[K] ((γ : Matrix (Fin 2) (Fin 2) K) 1 1) * (m : M3A) 2 2 = t3 := by sorry
