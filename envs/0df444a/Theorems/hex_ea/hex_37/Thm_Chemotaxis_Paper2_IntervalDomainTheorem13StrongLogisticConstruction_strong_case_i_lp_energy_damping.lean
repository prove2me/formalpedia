-- Prove2me | Theorems.hex_ea.hex_37.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13StrongLogisticConstruction_strong_case_i_lp_energy_damping
-- name    : Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction.strong_case_i_lp_energy_damping
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:59.365379+00:00
-- url     : https://prove2.me/theorems/ea37b59e-c1fb-57d2-85c4-e12dcf1085fe
-- title:
--   Conditional spatial moment damping under the strict logistic exponent gap and nonnegative sensitivity
-- statement:
--   Let $T>0$ and let $(u,v)$ be a classical solution pair on $0<t<T$ and $x\in[0,1]$, with cell density $u>0$ and signal concentration $v\ge0$ on the closed interval. The interior equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, with $u_x=v_x=0$ at both endpoints. Here $t$ is time, $x$ is position, and subscripts denote partial derivatives. The dimension parameter $N$ is a positive integer. The mobility exponent $m$, logistic exponent $\alpha$, and signal production exponent $\gamma$ are positive, as are the signal decay and production coefficients $\mu$ and $\nu$. The growth coefficient $a$ and sensitivity decay exponent $\beta$ are nonnegative. Assume a positive logistic damping coefficient $b$, a nonnegative sensitivity coefficient $\chi_0$, a real moment order $P>2$, and the strict inequality $m+\gamma-1<\alpha$.
--
--   Write $E_P(t)=\int_0^1|u(t,x)|^P\,dx$ for the spatial moment, with $dx$ denoting integration in position. To specify the time-independent remainder, set $r=P+m-1$, $s=P+\alpha$, $k=\chi_0(P-1)/r$, $c_1=k\beta$, and $c_2=k\nu$. Denote the weighted gradient moment absorption remainder by $W(r,s,\theta,\varepsilon)$ for the fixed system parameters, where $r$ is the moment exponent, $s$ the absorbing exponent, $\theta$ the weight exponent, and $\varepsilon$ the absorption coefficient. Denote the integral power absorption remainder by $A(q,s,c,\varepsilon)$, where $q$ is the power being absorbed and $c$ its coefficient. Then $C=c_1W(r,s,\beta,b/[4(c_1+1)])+A(r+\gamma,s,c_2,b/4)+A(P,s,a+1,b/2)$.
--
--   1. The remainder $C$ is nonnegative.
--   2. At every time $0<t<T$, the ordinary time derivative of the moment satisfies
--
--   $$
--   \frac{1}{P}\frac{d}{dt}E_P(t)+E_P(t)\le C.
--   $$
--
--   The mathematical role is to supply a differential damping inequality for the density moment throughout the classical existence interval, with a fixed remainder determined by the parameters and the moment order.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13LogisticPowerBounds.lean, lines 616-815, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Definitions.hex_12.hex_83.Def_Chemotaxis_Paper2_IntervalDomainTheorem13LogisticPowerBounds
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

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep

theorem Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction.strong_case_i_lp_energy_damping
    {p : CM2Params} {T P : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hb : 0 < p.b) (hchi : 0 ≤ p.χ₀) (hP : 2 < P)
    (hgap : p.m + p.γ - 1 < p.α) :
    0 ≤ strongCaseIDampingConstant p P ∧
      ∀ t, 0 < t → t < T →
      (1 / P) * deriv (fun τ => intervalDomainLpEnergy P u τ) t +
        intervalDomainLpEnergy P u t ≤ strongCaseIDampingConstant p P := by sorry
