-- Prove2me | Theorems.hex_fe.hex_94.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_boundary_max_point_right_M_strict
-- name    : Chemotaxis.Paper2.IntervalDomainMChiNonpos.boundary_max_point_right_M_strict
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:22:06.934505+00:00
-- url     : https://prove2.me/theorems/fe941c11-94fa-5986-b31d-6d2c760153fb
-- title:
--   Conditional upper bound retaining chemotaxis at a right-endpoint maximum
-- statement:
--   Let $T>0$ be the time horizon and let $u$ and $v$ be the population density and chemical concentration of a classical solution on $[0,1]$. For every time $s\in(0,T)$ and every spatial point $x\in[0,1]$, assume $u(s,x)>0$ and $v(s,x)\ge 0$. With subscripts denoting partial derivatives, the equations on $(0,T)\times(0,1)$ are $u_s=u_{xx}-\chi_0\partial_x\bigl(u^m v_x(1+v)^{-\beta}\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Both fields satisfy homogeneous Neumann conditions, so $u_x=v_x=0$ at both endpoints for every $s\in(0,T)$.
--
--   The parameter set includes a positive integer $N$, which does not enter the interval equations. The real parameters are the logistic growth and damping coefficients $a,b\ge 0$, the damping exponent $\alpha>0$, the density exponent $m>0$ in the chemotactic flux, the sensitivity exponent $\beta\ge 0$, the chemical decay and production coefficients $\mu,\nu>0$, the production exponent $\gamma>0$, and the chemotactic coefficient $\chi_0\le 0$.
--
--   For any fixed $t\in(0,T)$, let $\widetilde u(t,\cdot)$ agree with $u(t,\cdot)$ on $[0,1]$ and be zero elsewhere. The bound is conditional on $\widetilde u(t,y)\le\widetilde u(t,1)$ for every $y\in\mathbb R$. Then the time derivative at the fixed right endpoint satisfies
--
--   $$
--   \partial_t u(t,1)\le u(t,1)\bigl(a-bu(t,1)^\alpha\bigr)-\chi_0 u(t,1)^m\bigl(1+v(t,1)\bigr)^{-\beta}\bigl(\mu v(t,1)-\nu u(t,1)^\gamma\bigr).
--   $$
--
--   This inequality bounds the instantaneous rate of change at a right-endpoint spatial maximum while retaining the chemotactic contribution. In that contribution, the endpoint flux divergence is expressed in terms of the chemical decay and production balance under the homogeneous Neumann conditions.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMChiNonposMax.lean, lines 725-857, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_c7.Def_Chemotaxis_Paper2_IntervalDomainMChemDivBoundaryLimit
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

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Set
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainMChiNonpos.boundary_max_point_right_M_strict
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hχ : p.χ₀ ≤ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmaxlift : ∀ y, intervalDomainLift (u t) y ≤
      intervalDomainLift (u t) 1) :
    deriv (fun r => intervalDomainLift (u r) 1) t ≤
      intervalDomainLift (u t) 1 *
        (p.a - p.b * intervalDomainLift (u t) 1 ^ p.α) -
      p.χ₀ * classicalChemDivMPhysicalRep p u v t 1 := by sorry
