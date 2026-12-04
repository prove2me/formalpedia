-- Prove2me | Theorems.hex_e5.hex_df.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_cc_integral_mul_eq_of_pos
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_cc_integral_mul_eq_of_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:51:09.940492+00:00
-- url     : https://prove2.me/theorems/e5dfee3c-d5d9-508e-9cf4-89db0bcc6347
-- title:
--   Cuspidal Spectrum: exists cc integral mul eq of pos
-- statement:
--   The Cuspidal Spectrum construction uses the exists cc integral mul eq of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L528-L644
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L528-L644

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_cc_integral_mul_eq_of_pos (hn : 0 < n) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
    (U : Subgroup (AdelicGLn.integralFiniteGL K n)) (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
    (κ : archGroup K n → ℂ) (hκ : Continuous κ) (hκc : HasCompactSupport κ) :
    ∃ (F₀ : CompactlySupportedContinuousMap (normOneGL K n) ℂ) (c : ℝ), 0 < c ∧
      (∀ u ∈ U, ∀ x, F₀ (finOne K n u * x) = F₀ x) ∧
      ∀ Θ : normOneGL K n → ℂ, Continuous Θ → (∀ u ∈ U, ∀ x, Θ (x * finOne K n u) = Θ x) →
        ∫ x, F₀ x * Θ x ∂μ = c * ∫ a, κ a * Θ (archP K n a) ∂ν := by sorry
