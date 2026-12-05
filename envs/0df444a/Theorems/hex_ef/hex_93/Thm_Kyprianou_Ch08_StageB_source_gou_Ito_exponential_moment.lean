-- Prove2me | Theorems.hex_ef.hex_93.Thm_Kyprianou_Ch08_StageB_source_gou_Ito_exponential_moment
-- name    : Kyprianou.Ch08.StageB.source_gou_Ito_exponential_moment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:29:13.47716+00:00
-- url     : https://prove2.me/theorems/ef93643e-c719-5e4e-afcd-d6bfc7963701
-- title:
--   The actual OU stochastic convolution positive exponential moment
-- statement:
--   For the actual normalized stochastic integral of a generalized Ornstein–Uhlenbeck input, every positive exponential moment is finite and equals exp(A(v)−A(v exp(−rt))) for the stated Lévy Laplace primitive.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_gou_Ito_exponential_moment {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (M : GOUInput Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P M.driver) ψ)
    (hLog : GOUHasLogJumpIntegrability M.driver.triplet.levyMeasure)
    (t : ℝ≥0) (v : ℝ) (hv : 0 < v) :
    let r := M.meanReversion
    let c := Real.exp (-r*(t:ℝ))
    let A := fun z : ℝ => (1/r) * (∫ u in (0:ℝ)..z, ψ u/u)
    let E := fun w => Real.exp (v*c*M.stochasticIntegral t w)
    Integrable E P ∧ (∫ w, E w ∂P) = Real.exp (A v-A (c*v)) := by sorry
