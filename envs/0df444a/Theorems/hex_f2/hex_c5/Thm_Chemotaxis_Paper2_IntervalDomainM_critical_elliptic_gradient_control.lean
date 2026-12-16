-- Prove2me | Theorems.hex_f2.hex_c5.Thm_Chemotaxis_Paper2_IntervalDomainM_critical_elliptic_gradient_control
-- name    : Chemotaxis.Paper2.IntervalDomainM.critical_elliptic_gradient_control
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:58.5773+00:00
-- url     : https://prove2.me/theorems/f2c5c820-5abc-51c9-9d41-b66c496581cd
-- title:
--   Conditional weighted elliptic gradient estimate on the unit interval
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the population density and chemical concentration of a classical solution, with $u(s,x)>0$ and $v(s,x)\ge 0$ for every time $0<s<T$ and position $x\in[0,1]$. On $0<x<1$ the equations are $u_s=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, with $u_x=v_x=0$ at both endpoints for every $0<s<T$. Subscripts and $\partial_x$ denote the indicated time or spatial derivatives, understood classically. The real model parameters are the flux exponent $m>0$, the sensitivity decay exponent $\beta\ge 0$, the chemotactic strength $\chi_0$, the growth and damping coefficients $a,b\ge 0$, the reaction exponent $\alpha>0$, the chemical decay and production coefficients $\mu,\nu>0$, and the production exponent $\gamma>0$. The parameter set also includes a positive integer $N$, which does not enter the interval equations or the estimate.
--
--   The estimate is conditional on $\beta\ge 1$, $\chi_0>0$, and a real testing exponent $r>1$. Fix $0<t<T$ and put $\eta=2\beta-1$. At time $t$, let $J=\int_0^1 u^r|v_x|^2(1+v)^{-2\beta}\,dx$ be the weighted chemical gradient energy, $G=\int_0^1 u^{r-2}|u_x|^2\,dx$ the weighted density gradient energy, and $Y=\int_0^1 u^r\,dx$ the density power integral. Here all integrands are evaluated at $(t,x)$, $dx$ denotes integration in space, and vertical bars denote absolute value. Then
--   $$
--   \left(\frac{(r-1)\chi_0\eta}{r}-\frac{(r-1)\chi_0^2}{2}\right)J\le \frac{r-1}{2}G+\frac{(r-1)\chi_0\mu}{r}Y.
--   $$
--
--   The estimate compares a coefficient-weighted chemical gradient term with the density gradient energy and density power integral at the same time. It does not assert that the coefficient of $J$ is positive.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMCriticalLpSeed.lean, lines 175-309, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_ff.hex_b9.Def_Chemotaxis_Paper2_IntervalDomainMFiniteDescent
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
open Chemotaxis.Paper2.IntervalDomainM

theorem Chemotaxis.Paper2.IntervalDomainM.critical_elliptic_gradient_control
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hbeta : 1 ≤ p.β) (hp : 1 < pExp) (hchi : 0 < p.χ₀) :
    let eta := 2 * p.β - 1
    let J := descentVGradient pExp (2 * p.β) u v t
    let G := ∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ (pExp - 2) *
        |deriv (intervalDomainLift (u t)) x| ^ 2
    let Y := ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ pExp
    ((pExp - 1) * p.χ₀ * eta / pExp -
        (pExp - 1) * p.χ₀ ^ 2 / 2) * J ≤
      (pExp - 1) / 2 * G +
        ((pExp - 1) * p.χ₀ * p.μ / pExp) * Y := by sorry
