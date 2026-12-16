-- Prove2me | Theorems.hex_e3.hex_8b.Thm_Chemotaxis_Paper3_exists_fluxExpansionL2Data_of_strong_slice_generalM
-- name    : Chemotaxis.Paper3.exists_fluxExpansionL2Data_of_strong_slice_generalM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:11.2373+00:00
-- url     : https://prove2.me/theorems/e38bbb8d-a2f0-5556-abf6-8bfc3d7f6c50
-- title:
--   Conditional $L^2$ data for the derivative of the nonlinear chemotactic flux remainder
-- statement:
--   Let $p=(N,\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta)$ be a parameter set with $N$ a positive integer and all other entries real. Assume $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge0$, with no sign restriction on $\chi_0$. Here $\alpha$ is the reaction exponent, $\gamma$ the signal production exponent, $m$ the density exponent in the chemotactic flux, $\mu$ and $\nu$ the signal decay and production coefficients, $\chi_0$ the chemotactic coefficient, $a$ and $b$ the reaction coefficients, and $\beta$ the sensitivity exponent.
--
--   Let $u$ be the density and $v$ the signal of a classical solution on the closed unit interval up to time $T>0$. For every $0<s<T$, assume $u(s,x)>0$ and $v(s,x)\ge0$ on $[0,1]$. In the interior the equations are $u_s=u_{xx}-\chi_0\partial_x[u^m(1+v)^{-\beta}v_x]+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Both spatial derivatives $u_x$ and $v_x$ vanish at $x=0,1$ for every such $s$. Fix $t\in(0,T)$ and a constant equilibrium $(u_*,v_*)$ satisfying $u_*>0$, $v_*\ge0$, $u_*(a-bu_*^\alpha)=0$ and $\mu v_*=\nu u_*^\gamma$.
--
--   Write $w$ for the extension of $u(t,\cdot)$ by zero outside $[0,1]$. The linear and nonlinear remainder sources are $f_1=\nu\gamma u_*^{\gamma-1}(w-u_*)$ and $f_2=\nu(w^\gamma-u_*^\gamma)-f_1$. Assume both are integrable on $[0,1]$ and that the real cosine coefficients of each of $\nu w^\gamma$, $\nu u_*^\gamma$, $f_1$ and $f_2$ are square summable. Also assume each of $f_1$ and $f_2$ has weak $H^2$ regularity with homogeneous Neumann endpoint conditions and admits a continuous representative agreeing with it on $[0,1]$, with the same cosine coefficients and with absolutely summable Fourier coefficients after even periodic reflection.
--
--   For $j=1,2$, let $z_j$ be the signal obtained by applying the Neumann inverse of $-\partial_x^2+\mu$ to $f_j$. Write $z_j'$ for its resolved spatial gradient and use $z_j''=\mu z_j-f_j$ for its Laplacian profile. Let $I_*=[u_*/2,3u_*/2]$ and let $A$ be the maximum of $1$ and the fixed Lipschitz bound for $r\mapsto r^m$ on $I_*$ that also bounds the chain rule coefficient $mr^{m-1}$ there. The conclusion is conditional on real numbers $C>0$ and $M\ge0$ with $AM\le1$, on the bounds $w(x)\in I_*$ and $|w(x)-u_*|\le M$ for every $x\in[0,1]$, and on $|w'(x)|\le M$ for every $x\in(0,1)$. In addition, for every $x\in[0,1]$, each of $|z_1(x)|$, $|z_1'(x)|$ and $|z_1''(x)|$ is at most $CM$, and each of $|z_2(x)|$, $|z_2'(x)|$ and $|z_2''(x)|$ is at most $CM^2$.
--
--   Let $R$ denote the flux remainder profile, obtained by subtracting the linearized flux $u_*^m(1+v_*)^{-\beta}z_1'$ from the flux profile $u(t,\cdot)^m(1+v(t,\cdot))^{-\beta}v_x(t,\cdot)$. Then there exist derivative data with the following properties.
--
--   1. Their scaled amplitude and derivative bounds $B$ and $L$, derivative profile $F$, linear signal Laplacian profile $Z_1$ and associated constant $K$ satisfy
--   $$
--   B=AM,\qquad L=M,\qquad F=R',\qquad Z_1=z_1'',\qquad K=K_*.
--   $$
--   Here a prime on a flux profile denotes its ordinary spatial derivative. To specify $K_*$, let $U_*$ be the fixed ceiling for $r^m$ on $I_*$, let $q_*=(1+v_*)^{-\beta}$ be the equilibrium sensitivity, and put $Q_*=2\beta C$, $s_2=\sqrt{2}$ and $J_*=2|q_*|C+2CQ_*+2CU_*Q_*$. Then
--   $$
--   K_*=s_2\Bigl[s_2\bigl(s_2(J_*+|q_*|C)+U_*|q_*|C\bigr)+2CU_*Q_*\Bigr].
--   $$
--
--   2. The profile $F$ and the three Laplacian profiles $Z_1,Z_2,Z$ belong to $L^2([0,1])$ for Lebesgue measure. The data carry nonnegative constants $c_1,c_2,c_3$ such that
--   $$
--   \|Z_1\|_2\le c_1L,\qquad \|Z_2\|_2\le c_2BL,\qquad \|Z\|_2\le c_3L.
--   $$
--   The notation $\|\cdot\|_2$ denotes the unit interval $L^2$ norm. For every $x\in(0,1)$ the data also supply the pointwise bound
--   $$
--   |F(x)|\le J_w BL+|q_w|B|Z_1(x)|+U_w|q_w||Z_2(x)|+U_wQ_wL|Z(x)|.
--   $$
--   Here $q_w$ is the sensitivity scalar in the data, $U_w$ and $Q_w$ are their power and sensitivity bounds, and $J_w$ is the coefficient for the terms not involving signal Laplacians, determined by the bounds in the data and $q_w$. The constant associated with these data is $K=s_2[s_2(s_2(J_w+|q_w|c_1)+U_w|q_w|c_2)+U_wQ_wc_3]$.
--
--   The result supplies a derivative decomposition for the nonlinear flux remainder at one positive time. It identifies the two amplitude scales and the linear Laplacian term and fixes the associated $L^2$ constant independently of the solution trajectory.
-- source:
--   Chemotaxis/Paper3/IntervalDomainFluxExpansionL2GeneralM.lean, lines 31-354, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b9.hex_d5.Def_Chemotaxis_Paper3_IntervalDomainChemotaxisRemainderMode
import Definitions.hex_f5.hex_83.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionL2
import Definitions.hex_73.hex_67.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionL2GeneralM
import Definitions.hex_62.hex_92.Def_Chemotaxis_Paper3_IntervalDomainSignalC2Transfer
import Definitions.hex_7e.hex_72.Def_Chemotaxis_Paper3_IntervalDomainSolutionSignalDecomposition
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
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.exists_fluxExpansionL2Data_of_strong_slice_generalM
    {p : CM2Params} {T t uStar vStar M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (Hquad : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar (u t)))
    (C : ℝ) (hC : 0 < C)
    (hsignal : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3LinearSignalValue p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalGradient p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalLaplacian p uStar (u t) x| ≤ C * M ∧
      |paper3QuadraticSignalValue p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalGradient p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalLaplacian p uStar (u t) x| ≤ C * M ^ 2)
    (hM0 : 0 ≤ M)
    (hscaledM1 : paper3FluxExpansionPowerFactor p uStar * M ≤ 1)
    (hu_near : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) x ∈ Set.Icc (uStar / 2) (3 * uStar / 2))
    (hphi_sup : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalPerturbationProfile uStar (u t) x| ≤ M)
    (hwx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (intervalDomainLift (u t)) x| ≤ M) :
    ∃ H : EliminatedFluxDerivativeExpansionL2Data,
      H.bounds.M = paper3FluxExpansionPowerFactor p uStar * M ∧
        H.bounds.L = M ∧
        H.profile = deriv (paper3ChemFluxRemainderProfileM
          p uStar vStar (u t) (v t)) ∧
        H.z1xx = paper3LinearSignalLaplacian p uStar (u t) ∧
        H.l2Constant =
          paper3FluxExpansionL2ConstantGeneralM p uStar vStar C := by sorry
