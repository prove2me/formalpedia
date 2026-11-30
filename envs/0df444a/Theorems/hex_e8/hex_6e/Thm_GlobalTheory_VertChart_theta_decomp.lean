-- Prove2me | Theorems.hex_e8.hex_6e.Thm_GlobalTheory_VertChart_theta_decomp
-- name    : GlobalTheory.VertChart.theta_decomp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:00:55.716457+00:00
-- url     : https://prove2.me/theorems/e86e2b45-8bfb-58cf-9ad8-c211718b0dce
-- title:
--   Vert Chart: theta decomp
-- statement:
--   The Vert Chart construction uses the theta decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagChartWeightCurvature.lean#L93-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagChartWeightCurvature.lean#L93-L112

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram Filter Topology
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.VertChart
variable {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι]
variable {n : ℕ} {U : Set (ι → ℂ)} {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E}
  {π : E → ι → ℂ} {A e : E → Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.VertChart.theta_decomp (hF : IsFlagFamily Y U π A) (hE : IsUnitaryFlagFrame Y H π A e) {y ξ : E}
    (hy : y ∈ Y) (hv : fderiv ℂ π y ξ = 0) :
    thetaOneZero H π e y ξ = ((A y)⁻¹ * e y)⁻¹ * mdel (fun x => (A x)⁻¹ * e x) y ξ +
      ((A y)⁻¹ * e y)⁻¹ * flagDeriv A y ξ * ((A y)⁻¹ * e y) := by sorry
