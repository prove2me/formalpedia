-- Prove2me | Theorems.hex_f8.hex_07.Thm_Chemotaxis_Paper3_intervalDomainSpatialMin_slope_isBoundedUnder_of_positiveGlobalBoundedSolution
-- name    : Chemotaxis.Paper3.intervalDomainSpatialMin_slope_isBoundedUnder_of_positiveGlobalBoundedSolution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:11.860402+00:00
-- url     : https://prove2.me/theorems/f8079426-80af-5869-b8f5-7a697ab09b81
-- title:
--   Lower boundedness of the right difference quotients of the spatial minimum of the density for positive global bounded solutions with linear flux
-- statement:
--   Let $\alpha,\gamma,\mu,\nu>0$, $a,b\ge 0$, $\beta\ge 0$ and $\chi_0\in\mathbb R$ be fixed parameters. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$ with homogeneous Neumann conditions at $x=0$ and $x=1$ and with flux linear in $u$
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Bigl(\frac{u\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma}.
--   $$
--   A pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold. (a) $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$. (b) For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$, with one-sided derivatives at the endpoints. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives $u_t$ and $v_t$, and $u$, $v$, $u_t$, $v_t$ are jointly continuous on $(0,T)\times[0,1]$. (c) The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$. (d) For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   A pair $(u,v)$ of real functions on $(0,\infty)\times[0,1]$ is called a positive global bounded solution if it is a positive classical solution on $(0,T)$ for every $T>0$, if there is a constant $M$ with $\sup_{x\in[0,1]}|u(t,x)|\le M$ for all sufficiently large $t$, and if $u(t,x)>0$ for all $t>0$ and $x\in(0,1)$.
--
--   Let $(u,v)$ be a positive global bounded solution and put
--   $$
--   m_u(t)=\inf_{x\in[0,1]}u(t,x),\qquad t>0 .
--   $$
--   Then for every $t>0$ there exist a real number $B$ and $\delta>0$ such that
--   $$
--   \frac{m_u(t+h)-m_u(t)}{h}\ge B\qquad\text{for all }h\in(0,\delta).
--   $$
--
--   The result says that at every time $t>0$ the right difference quotients of the spatial minimum of the density are bounded below near $h=0$, equivalently that the lower right Dini derivative of $m_u$ at $t$ is greater than $-\infty$. The bound $B$ may depend on $t$ and on the solution. It is a one-sided regularity property of the minimum of a positive global bounded solution.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceSlopeBound.lean, lines 15-87, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e3.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainSpatialMin_slope_isBoundedUnder_of_positiveGlobalBoundedSolution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      IsBoundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) -
              intervalDomainSpatialMin u t) / h) := by sorry
