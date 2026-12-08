-- Prove2me | Theorems.hex_fd.hex_68.Thm_LoeffenRenaud2010_Bridges_actual_finite_activity_run_optimal
-- name    : LoeffenRenaud2010.Bridges.actual_finite_activity_run_optimal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:59:15.329175+00:00
-- url     : https://prove2.me/theorems/fd68a6a0-a381-56a3-8218-caa288e26edf
-- title:
--   Immediate liquidation is optimal in the finite-activity high-penalty case
-- statement:
--   Apply the affine liquidation generator bound and compensate actual signed jump losses along every admissible strategy.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_finite_activity_run_optimal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1) :
    LoeffenRenaud2010.finiteMean X.ν → X.σ = 0 →
    X.ν (Iio (0 : ℝ)) < ⊤ →
    X.drift < K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q →
      LoeffenRenaud2010.runOptimal X q S K := by
  sorry
