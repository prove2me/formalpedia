-- Prove2me | Theorems.hex_e8.hex_0b.Thm_Chemotaxis_Paper3_intervalDomainM_chiNonpos_supNorm_decay_if_above_capacity_add
-- name    : Chemotaxis.Paper3.intervalDomainM_chiNonpos_supNorm_decay_if_above_capacity_add
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:13.224728+00:00
-- url     : https://prove2.me/theorems/e80b8ade-baf8-56db-a9ba-431e74983698
-- title:
--   Conditional exponential decay of the supremum norm above the carrying level for nonpositive chemotactic sensitivity
-- statement:
--   Let $\alpha,\gamma,m,\mu,\nu>0$, $\beta\ge0$ and $a,b>0$ be parameters, and let $\chi_0\le0$ be the chemotactic sensitivity.
--
--   On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Big(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Big)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. Here $\chi_0$ is the chemotactic sensitivity, $m$ the exponent of the density in the flux, $\beta$ the saturation exponent of the signal, $a$ and $b$ the growth and crowding rates, $\alpha$ the crowding exponent, $\mu$ the signal decay rate, $\nu$ the signal production rate and $\gamma$ the production exponent.
--
--   For $T>0$, a pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives. The functions $u$, $v$, $u_t$ and $v_t$ are jointly continuous on $(0,T)\times[0,1]$.
--
--   3. The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   4. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   A pair $(u,v)$ is called a positive global bounded solution if $(u,v)$ is a positive classical solution on $(0,T)$ for every $T>0$, if $u>0$ on $(0,\infty)\times(0,1)$, and if there exist $M\in\mathbb R$ and $t_1\in\mathbb R$ with $\sup_{x\in[0,1]}|u(t,x)|\le M$ for all $t\ge t_1$.
--
--   Let $(u,v)$ be a positive global bounded solution. Write $\|u(t)\|_\infty=\sup_{x\in[0,1]}|u(t,x)|$ and let $\bar u=(a/b)^{1/\alpha}$ be the carrying level of the logistic term. Let $\varepsilon>0$ and $t\ge1$ and assume that at this time
--   $$
--   \|u(t)\|_\infty>\bar u+\varepsilon .
--   $$
--   Then
--   $$
--   \|u(t)\|_\infty\le\|u(1)\|_\infty\,\exp\Big(\big(a-b\,(\bar u+\varepsilon)^{\alpha}\big)(t-1)\Big).
--   $$
--   The coefficient $a-b(\bar u+\varepsilon)^{\alpha}$ in the exponent is negative.
--
--   The result is conditional on the assumption that the supremum norm at the time $t$ exceeds $\bar u+\varepsilon$. It gives, for nonpositive chemotactic sensitivity, a bound on $\|u(t)\|_\infty$ by $\|u(1)\|_\infty$ times an exponentially decaying factor with rate $b(\bar u+\varepsilon)^{\alpha}-a>0$, for each time $t\ge1$ at which this assumption holds.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMNegativeSensitivity.lean, lines 163-254, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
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
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainM_chiNonpos_supNorm_decay_if_above_capacity_add
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {ε t : ℝ} (hε : 0 < ε) (ht : 1 ≤ t)
    (habove : (p.a / p.b) ^ (1 / p.α) + ε <
      intervalDomainM.supNorm (u t)) :
    intervalDomainM.supNorm (u t) ≤
      intervalDomainM.supNorm (u 1) *
        Real.exp ((p.a - p.b *
          (((p.a / p.b) ^ (1 / p.α) + ε) ^ p.α)) * (t - 1)) := by sorry
