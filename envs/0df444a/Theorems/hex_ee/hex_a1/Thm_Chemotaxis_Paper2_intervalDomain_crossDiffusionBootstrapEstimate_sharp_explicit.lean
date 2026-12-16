-- Prove2me | Theorems.hex_ee.hex_a1.Thm_Chemotaxis_Paper2_intervalDomain_crossDiffusionBootstrapEstimate_sharp_explicit
-- name    : Chemotaxis.Paper2.intervalDomain_crossDiffusionBootstrapEstimate_sharp_explicit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:43.686416+00:00
-- url     : https://prove2.me/theorems/eea17b97-bca5-5c15-9f4f-e975c694d133
-- title:
--   Conditional sharp-exponent cross-diffusion estimate on the unit interval
-- statement:
--   Let $T>0$ and let $u$ and $v$ be a classical population density and chemical concentration on $[0,1]$ for times $0<t<T$. Assume $u>0$ and $v\geq 0$ throughout the closed interval, with homogeneous Neumann conditions $u_x=v_x=0$ at both endpoints. In the interior the equations are $u_t=u_{xx}-\chi_0\partial_x J+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Here $J$ is the chemotactic flux with sensitivity factor $(1+v)^{-\beta}$, $\chi_0$ is its real coupling coefficient, $a\geq 0$ is the growth rate, $b\geq 0$ is the damping coefficient, $\alpha>0$ is the damping exponent, $\mu>0$ and $\nu>0$ are the chemical decay and production coefficients, and $\gamma>0$ is the production exponent. The model parameter set also includes a positive integer $N$ and a positive real parameter $m$, while the spatial domain here is the unit interval.
--
--   The estimate is conditional on the sensitivity exponent satisfying $\beta\geq 1$. For every real energy exponent $p>1$ and every diffusion allowance $\varepsilon>0$, the following holds at every time $0<t<T$, where $\mathcal C_p(t)$ is the cross-diffusion energy term of the profiles $u(t,\cdot)$ and $v(t,\cdot)$ and $u_x$ denotes the spatial derivative of $u$.
--
--   $$
--   \mathcal C_p(t)\leq \varepsilon\int_0^1 u(t,x)^{p-2}|u_x(t,x)|^2\,dx+C_{p,\varepsilon}\int_0^1 u(t,x)^{p+\gamma}\,dx.
--   $$
--
--   The coefficient is $C_{p,\varepsilon}=\dfrac{1}{4\varepsilon}\left(\dfrac{1}{r}+\dfrac{\theta(2\beta-1)^q K_q}{q}\right)$, where $q=(p+\gamma)/\gamma$ and $r=(p+\gamma)/p$ are conjugate exponents, $\theta(2\beta-1)$ is the sensitivity factor in the coefficient evaluated at $2\beta-1$, and $K_q$ is the unit-interval weighted gradient constant for the model parameters at exponent $q$. This coefficient is independent of the solution and of $T$.
--
--   The estimate splits the cross-diffusion energy into a term controlled by the weighted diffusion integral with the prescribed coefficient $\varepsilon$ and a remainder controlled by the population moment at the exponent $p+\gamma$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainSharpCrossDiffusionBootstrap.lean, lines 121-351, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_f0.hex_f2.Def_Chemotaxis_Paper2_IntervalDomainSharpCrossDiffusionBootstrap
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
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.Paper2.intervalDomain_crossDiffusionBootstrapEstimate_sharp_explicit
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hbeta : 1 ≤ p.β) {eps pExp : ℝ}
    (heps : 0 < eps) (hpExp : 1 < pExp) :
    ∀ t, 0 < t → t < T →
      intervalDomain.crossDiffusionEnergyTerm p pExp (u t) (v t) ≤
        eps * intervalDomain.integral (fun x =>
          (u t x) ^ (pExp - 2) * (intervalDomain.gradNorm (u t) x) ^ 2) +
        intervalDomainSharpCrossDiffusionConstant p pExp eps *
          intervalDomain.integral (fun x => (u t x) ^ (pExp + p.γ)) := by sorry
