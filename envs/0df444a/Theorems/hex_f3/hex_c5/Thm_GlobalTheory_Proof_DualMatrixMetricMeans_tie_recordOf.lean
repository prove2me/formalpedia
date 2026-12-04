-- Prove2me | Theorems.hex_f3.hex_c5.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_tie_recordOf
-- name    : GlobalTheory.Proof.DualMatrixMetricMeans.tie_recordOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:43:37.498118+00:00
-- url     : https://prove2.me/theorems/f3c5092d-e1c2-5601-9dd8-245653fa9220
-- title:
--   Dual Matrix Metric Means: tie record Of
-- statement:
--   The Dual Matrix Metric Means construction uses the tie record Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L345-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L345-L354

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix MatrixOrder ComplexOrder
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.PairingDivisionLocalBalance Formalism.HN GlobalTheory.IndefiniteRowSideFullHecke.InfinitePlaceDepthSums
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DualMatrixMetricMeans
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}

theorem GlobalTheory.Proof.DualMatrixMetricMeans.tie_recordOf (Df : DefSide Bs) {a : ℕ} (XM : InfinitePlace K → Matrix (Fin a) (Fin a) ℂ)
    (vm : (Fin (Df.nV Bs.μ0) → K) →ₗ[K] Module.Dual K (Fin a → K)) (E : Type) [Field E] [NumberField E]
    (S0 : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))) (v₀ : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (k t g₁ g₂ p p' : ℕ) (C b : ℝ) :
    LinTie (recordOf Df XM vm E S0 v₀ k t g₁ g₂ p p') XM vm ∧
      NumTie (recordOf Df XM vm E S0 v₀ k t g₁ g₂ p p') E S0
        ((recordOf Df XM vm E S0 v₀ k t g₁ g₂ p p').ee C b) C b := by sorry
