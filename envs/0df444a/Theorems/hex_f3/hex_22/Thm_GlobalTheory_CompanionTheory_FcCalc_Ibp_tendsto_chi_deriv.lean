-- Prove2me | Theorems.hex_f3.hex_22.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_tendsto_chi_deriv
-- name    : GlobalTheory.CompanionTheory.FcCalc.Ibp.tendsto_chi_deriv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:43:27.358672+00:00
-- url     : https://prove2.me/theorems/f32204d6-4dc5-5dd7-83ea-103bbfe2efcb
-- title:
--   Ibp: tendsto chi deriv
-- statement:
--   The Ibp construction uses the tendsto chi deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevIntegrationByParts.lean#L106-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevIntegrationByParts.lean#L106-L131

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_26.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfContinuousOn
import Definitions.hex_95.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevIntegrationByParts
import Theorems.hex_2e.hex_f2.Thm_GlobalTheory_CompanionTheory_WeightIbp_isOpen_invertible
import Theorems.hex_75.hex_0e.Thm_GlobalTheory_CompanionTheory_WeightIbp_val_mem_invertible
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_CompanionTheory_WeightIbp_weight_ibp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcCalc GlobalTheory.CompanionTheory.FcCalc.Ibp
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.WeightIbp (isOpen_invertible val_mem_invertible weight_ibp)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n))

theorem GlobalTheory.CompanionTheory.FcCalc.Ibp.tendsto_chi_deriv (hL : LgFacts) {X : Mat n} {C : ℝ} (hC : ∀ x ∈ GLs n, |fderiv ℝ lg x (x * X)| ≤ C)
    {h : G n → ℂ} (hh : Integrable h μ) :
    Tendsto (fun k : ℕ => ∫ y : G n, ((fderiv ℝ (chi ((k : ℝ) + 1)) y.val (y.val * X) : ℝ) : ℂ) * h y ∂μ) atTop (𝓝 0) := by sorry
