-- Prove2me | Theorems.hex_f7.hex_78.Thm_Chemotaxis_Paper2_IntervalDomainM_elliptic_power_preestimate
-- name    : Chemotaxis.Paper2.IntervalDomainM.elliptic_power_preestimate
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:32.170824+00:00
-- url     : https://prove2.me/theorems/f778b9e5-508a-5e51-9545-4272c3e09663
-- title:
--   Elliptic power estimate for the chemical concentration
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the population density and chemical concentration of a classical parabolic–elliptic chemotaxis solution on the unit interval $[0,1]$ for times $0<t<T$. At every such time, $u(t,x)>0$ and $v(t,x)\ge 0$ for every $x\in[0,1]$. Both fields have zero outward normal derivative at $x=0$ and $x=1$. In the interior $0<x<1$ they satisfy $\partial_t u=\partial_{xx}u-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}\partial_x v\bigr)+u(a-bu^\alpha)$ and $0=\partial_{xx}v-\mu v+\nu u^\gamma$. Here $x$ is position, $\partial_t$ denotes time differentiation, and $\partial_x$ and $\partial_{xx}$ denote first and second spatial differentiation. The real coefficient $\chi_0$ scales chemotaxis, $m>0$ is the density exponent in the flux, and $\beta\ge 0$ is the sensitivity exponent. The constants $a,b\ge 0$ are the growth and damping coefficients, and $\alpha>0$ is the damping exponent. The constants $\mu,\nu>0$ are the chemical decay and production coefficients, and $\gamma>0$ is the production exponent. The parameter set also includes a positive integer $N$, which does not enter the estimate.
--
--   For every time $t$ with $0<t<T$ and every real exponent $q>1$,
--   $$
--   \mu\int_0^1 v(t,x)^q\,dx \le \nu\int_0^1 u(t,x)^\gamma v(t,x)^{q-1}\,dx.
--   $$
--   Here $dx$ denotes integration with respect to position on the unit interval.
--
--   The estimate bounds the decay-weighted $q$th moment of the chemical concentration by the chemical production term weighted by the $(q-1)$st power of that concentration at the same time.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMWeightedGradient.lean, lines 278-400, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainM.elliptic_power_preestimate
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hq : 1 < q) :
    p.μ * (∫ x in (0 : ℝ)..1, intervalDomainLift (v t) x ^ q) ≤
      p.ν * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ p.γ *
          intervalDomainLift (v t) x ^ (q - 1)) := by sorry
