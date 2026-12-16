-- Prove2me | Theorems.hex_e8.hex_f2.Thm_Chemotaxis_Paper2_IntervalDomainRestartedLpLinf_intervalConjugateKernelOperator_Lp_integral_le
-- name    : Chemotaxis.Paper2.IntervalDomainRestartedLpLinf.intervalConjugateKernelOperator_Lp_integral_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:27:37.46053+00:00
-- url     : https://prove2.me/theorems/e8f2a382-46e1-5f22-8040-5b663a11ed0b
-- title:
--   Spatial $L^p$ bound for the differentiated Neumann heat-kernel operator
-- statement:
--   Let $t>0$ be the elapsed heat time and let $r,p>1$ be finite real Hölder conjugates, so $1/r+1/p=1$. Let $f$ be a real-valued function on $\mathbb R$ whose restriction to $[0,1]$ is Lebesgue measurable up to null sets and has finite $p$th absolute moment there. Write $K(t,x,y)$ for the full Neumann heat kernel of the unit interval, with output coordinate $x$ and integration coordinate $y$. Define $\mathcal B_t f(x)=-\int_0^1 \partial_y K(t,x,y)f(y)\,dy$, where $\partial_y$ differentiates in the integration coordinate. All spatial integrations are with respect to Lebesgue measure. Then
--   $$
--   \int_0^1 |\mathcal B_t f(x)|^p\,dx \le \left(\frac{t^{-1/2}}{\sqrt{\pi}}\right)^p\int_0^1 |f(y)|^p\,dy.
--   $$
--
--   This estimate controls the $p$th power of the spatial $L^p$ norm of the differentiated kernel operator by that of its input, with explicit dependence on the elapsed heat time.
-- source:
--   Chemotaxis/Paper2/IntervalDomainRestartedLpLinf.lean, lines 396-560, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6a.hex_93.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelMap
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter
open scoped Topology Interval ENNReal
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.Paper2
open Chemotaxis.HeatKernelGradientEstimates

theorem Chemotaxis.Paper2.IntervalDomainRestartedLpLinf.intervalConjugateKernelOperator_Lp_integral_le
    {t r p : ℝ} (ht : 0 < t) (hrp : r.HolderConjugate p)
    {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (intervalMeasure 1)) :
    (∫ x, |intervalConjugateKernelOperator t f x| ^ p
        ∂ intervalMeasure 1) ≤
      (heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ))) ^ p *
        ∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1 := by sorry
