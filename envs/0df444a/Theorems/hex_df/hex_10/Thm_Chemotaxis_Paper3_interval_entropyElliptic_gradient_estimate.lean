-- Prove2me | Theorems.hex_df.hex_10.Thm_Chemotaxis_Paper3_interval_entropyElliptic_gradient_estimate
-- name    : Chemotaxis.Paper3.interval_entropyElliptic_gradient_estimate
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:15.714372+00:00
-- url     : https://prove2.me/theorems/df100fd1-950e-56a0-a84f-a1cc3c4bfae6
-- title:
--   Conditional weighted elliptic gradient estimate relative to a constant equilibrium
-- statement:
--   Let $U$ and $V$ be real-valued functions of a real spatial variable, representing the density and signal on $I=[0,1]$. Assume $U$ is continuous and strictly positive on $I$, and assume $V$ is nonnegative and twice continuously differentiable on $I$, with its ordinary derivative $V'$ continuous on $I$. Let $\mu,\nu>0$ be the signal removal and production coefficients, let $\gamma>0$ be the production exponent, and let $\beta\ge0$ be the signal sensitivity exponent. Assume $V''(x)=\mu V(x)-\nu U(x)^\gamma$ for every $x\in(0,1)$ and impose $V'(0)=V'(1)=0$. Let $u_*>0$ and $v_*\ge0$ be constant reference values satisfying the elliptic equilibrium relation $\mu v_*=\nu u_*^\gamma$. Define $\widetilde\beta=\max\{0,\min\{1,2\beta-1\}\}$. Conditional on these assumptions,
--
--   $$
--   (1+\widetilde\beta v_*)\int_0^1\bigl(V'(x)\bigr)^2(1+V(x))^{-2\beta}\,dx
--   \le \frac{\nu^2}{4\mu}\int_0^1\bigl(U(x)^\gamma-u_*^\gamma\bigr)^2\,dx.
--   $$
--
--   The estimate controls the weighted squared signal gradient by the squared deviation of the density power from its equilibrium value, with the equilibrium-dependent factor retained on the gradient side.
-- source:
--   Chemotaxis/Paper3/IntervalDomainEntropyEllipticGradient.lean, lines 42-270, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.interval_entropyElliptic_gradient_estimate
    {mu nu beta gamma uStar vStar : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu)
    (hbeta : 0 ≤ beta) (_hgamma : 0 < gamma)
    (_huStar : 0 < uStar) (hvStar : 0 ≤ vStar)
    {U V : ℝ → ℝ}
    (hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1))
    (hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x)
    (hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1))
    (hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1))
    (hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x)
    (hVxx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv V) x = mu * V x - nu * U x ^ gamma)
    (hNeu0 : deriv V 0 = 0) (hNeu1 : deriv V 1 = 0)
    (heq : mu * vStar = nu * uStar ^ gamma) :
    (1 + betaTilde beta * vStar) *
        (∫ x in (0 : ℝ)..1,
          (deriv V x) ^ 2 * (1 + V x) ^ (-2 * beta)) ≤
      nu ^ 2 / (4 * mu) *
        (∫ x in (0 : ℝ)..1, (U x ^ gamma - uStar ^ gamma) ^ 2) := by sorry
