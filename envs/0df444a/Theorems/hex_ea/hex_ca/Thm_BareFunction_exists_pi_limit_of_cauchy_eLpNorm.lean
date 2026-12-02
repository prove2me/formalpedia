-- Prove2me | Theorems.hex_ea.hex_ca.Thm_BareFunction_exists_pi_limit_of_cauchy_eLpNorm
-- name    : BareFunction.exists_pi_limit_of_cauchy_eLpNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:32:56.198802+00:00
-- url     : https://prove2.me/theorems/eacab578-2674-4cd2-96e7-275c67eef8d0
-- title:
--   Bare Function: exists pi limit of cauchy e Lp Norm
-- statement:
--   **Combined Cauchy → limit + components for Pi-valued sequences.**
--   If G n is Cauchy in eLpNorm and each G n is in Lp, then there exists a bare
--   function Gext in Lp with vector and component convergence.
--   Reduces to scalar Lp ℝ completeness per component, then reassembles.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L305-L442
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L305-L442

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
open BareFunction
variable {d : ℕ}
set_option maxHeartbeats 6400000

theorem BareFunction.exists_pi_limit_of_cauchy_eLpNorm
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {G : ℕ → α → (Fin d → ℝ)}
    (hG_memLp : ∀ n, MemLp (G n) p μ)
    (hG_cauchy : Tendsto (fun nm : ℕ × ℕ =>
      eLpNorm (fun x => G nm.1 x - G nm.2 x) p μ) atTop (nhds 0)) :
    ∃ Gext : α → (Fin d → ℝ),
      MemLp Gext p μ ∧
      (∀ i : Fin d, MemLp (fun x => Gext x i) p μ) ∧
      Tendsto (fun n => eLpNorm (fun x => G n x - Gext x) p μ) atTop (nhds 0) ∧
      ∀ i : Fin d,
        Tendsto (fun n => eLpNorm (fun x => G n x i - Gext x i) p μ)
          atTop (nhds 0) := by sorry
