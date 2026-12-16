-- Prove2me | Theorems.hex_ef.hex_d2.Thm_Chemotaxis_Paper2_IntervalDomainMConjugateDuhamelMap_chemFluxMLifted_diff_bound_of_pos_slice
-- name    : Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap.chemFluxMLifted_diff_bound_of_pos_slice
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:07:37.953487+00:00
-- url     : https://prove2.me/theorems/efd2369f-1876-5d9a-a339-540e2cc73baa
-- title:
--   Conditional Lipschitz estimate for the nonlinear chemotactic flux
-- statement:
--   Let $c,M,d$ be real numbers with $0<c\le M$ and $d\ge0$. Assume that $u$ and $w$ are continuous real density profiles on $[0,1]$ and that for every $x\in[0,1]$ they satisfy $c\le u(x)$, $c\le w(x)$, $|u(x)|\le M$, $|w(x)|\le M$, and $|u(x)-w(x)|\le d$. For either profile $f$, let $v_f$ be its elliptic chemical response, satisfying $-v_f''+\mu v_f=\nu f^\gamma$ on $(0,1)$ and $v_f'(0)=v_f'(1)=0$, where primes denote spatial derivatives. Write $F_f$ for the flux $f^m v_f'/(1+v_f)^\beta$ on $[0,1]$, extended by zero outside it. The parameters $m>0$ and $\beta\ge0$ are the density and sensitivity exponents of the flux, $\mu>0$ is the chemical decay coefficient, and $\nu>0$ and $\gamma>0$ are the production coefficient and exponent. The positive integer parameter $N$, the real chemotactic coefficient $\chi_0$, and the logistic parameters $a,b\ge0$ and $\alpha>0$ do not enter this estimate.
--
--   For a power exponent $q>0$, put $L_q=q(c^{q-1}+M^{q-1})$. Define the spectral factors by
--   $$
--   R=\left(\sum_{k=0}^{\infty}\frac{1}{(\mu+(k\pi)^2)^2}\right)^{1/2},\qquad G=\left(\sum_{k=0}^{\infty}\frac{(k\pi)^2}{(\mu+(k\pi)^2)^2}\right)^{1/2}.
--   $$
--   Here $k$ indexes the unit-interval Neumann modes, $(k\pi)^2$ is their eigenvalue for the negative Laplacian, and $R$ and $G$ are the square-sum norms of the chemical resolvent and its spatial derivative multipliers. Conditional on the stated profile bounds and continuity, the following holds for every real spatial argument $y$.
--   $$
--   |F_u(y)-F_w(y)|\le\Bigl[L_m G(2\nu M^\gamma)+M^mG(2\nu L_\gamma)+M^mG(2\nu M^\gamma)\,\beta R(2\nu L_\gamma)\Bigr]d.
--   $$
--
--   The estimate gives an explicit uniform Lipschitz bound for the flux difference in terms of a uniform density difference on a class of profiles bounded away from zero.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateDuhamelMap.lean, lines 116-245, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_29.hex_d0.Def_Chemotaxis_Paper2_IntervalDomainMConjugateDuhamelMap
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
import Mathlib.Analysis.Normed.Group.Tannery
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
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz
open Chemotaxis.IntervalResolverWeakBounds
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap.chemFluxMLifted_diff_bound_of_pos_slice
    (p : CM2Params) {c M d : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hd_nn : 0 ≤ d)
    {u w : intervalDomainPoint → ℝ}
    (hu_bound : ∀ x, |u x| ≤ M) (hu_floor : ∀ x, c ≤ u x)
    (hu_cont : Continuous u)
    (hw_bound : ∀ x, |w x| ≤ M) (hw_floor : ∀ x, c ≤ w x)
    (hw_cont : Continuous w)
    (hd : ∀ x, |u x - w x| ≤ d) (y : ℝ) :
    |chemFluxMLifted p u y - chemFluxMLifted p w y| ≤
      (powerLip p.m c M *
          (Real.sqrt (∑' k : ℕ,
            (intervalNeumannResolverGradWeight p k) ^ 2) *
              (2 * (p.ν * M ^ p.γ))) +
        M ^ p.m *
          (Real.sqrt (∑' k : ℕ,
            (intervalNeumannResolverGradWeight p k) ^ 2) *
              (2 * (p.ν * powerLip p.γ c M))) +
        M ^ p.m *
          (Real.sqrt (∑' k : ℕ,
            (intervalNeumannResolverGradWeight p k) ^ 2) *
              (2 * (p.ν * M ^ p.γ))) * p.β *
          (Real.sqrt (∑' k : ℕ,
            (intervalNeumannResolverWeight p k) ^ 2) *
              (2 * (p.ν * powerLip p.γ c M)))) * d := by sorry
