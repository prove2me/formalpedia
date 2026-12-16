-- Prove2me | Theorems.hex_eb.hex_e5.Thm_Chemotaxis_Paper2_intervalConjugateDuhamel_secondDeriv_intervalIntegrable_Icc_of_late_deriv_holder
-- name    : Chemotaxis.Paper2.intervalConjugateDuhamel_secondDeriv_intervalIntegrable_Icc_of_late_deriv_holder
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:27:35.66916+00:00
-- url     : https://prove2.me/theorems/ebe59c91-c547-53c2-9f1c-4ea0cdecca7e
-- title:
--   Conditional time integrability of the second conjugate-kernel derivative
-- statement:
--   Fix a real observation time $t>0$, a Hölder exponent $0<\theta<1$, nonnegative real constants $C,H$, and a real derivative bound $D$. Let $F(s,y)$ be a jointly measurable real flux on $\mathbb R^2$, with time variable $s$ and spatial variable $y$. This conditional result assumes that, for every real $s$, the slice $F_s=F(s,\cdot)$ is Lebesgue integrable on $[0,1]$ and satisfies $F_s(0)=F_s(1)=0$. Assume $|F(s,y)|\le C$ for all real $s,y$. For every $0<s<t$, assume that $F_s$ is continuous on $\mathbb R$, differentiable at every $z\in(0,1)$, and has a Lebesgue-integrable spatial derivative on $[0,1]$. For every $t/2<s<t$, assume $|F_s'(z)|\le D$ for all real $z$ and $|F_s'(z)-F_s'(w)|\le H|z-w|^\theta$ for every $z,w\in(0,1)$. The derivative is taken as zero at points where it does not exist.
--
--   For elapsed time $r>0$, let $K(r,x,y)$ be the full Neumann kernel on $[0,1]$ and set $B(r)Q(x)=-\int_0^1\partial_y K(r,x,y)Q(y)\,dy$ for a spatial input $Q$. At each fixed evaluation point $x\in[0,1]$, the function of $s$ belongs to the space $L^1([0,t])$ of Lebesgue-integrable functions.
--   $$
--   \bigl[s\longmapsto \partial_x^2\bigl(B(t-s)F_s\bigr)(x)\bigr]\in L^1([0,t]).
--   $$
--
--   The result ensures that the integrated second spatial derivative of the conjugate term is defined as a Lebesgue integral in time at each spatial point, including both endpoints.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateDuhamelSpatialC2.lean, lines 471-610, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6a.hex_93.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelMap
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open MeasureTheory Filter
open scoped Topology
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure intervalSet)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)

theorem Chemotaxis.Paper2.intervalConjugateDuhamel_secondDeriv_intervalIntegrable_Icc_of_late_deriv_holder
    {t theta CQ CQd HQd : ℝ} (ht : 0 < t)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hCQ : 0 ≤ CQ) (hHQd : 0 ≤ HQd)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hF_cont : ∀ s ∈ Set.Ioo (0 : ℝ) t, Continuous (F s))
    (hF_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (F s) (deriv (F s) z) z)
    (hF_deriv_int : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      IntervalIntegrable (deriv (F s)) volume 0 1)
    (hF0 : ∀ s, F s 0 = 0) (hF1 : ∀ s, F s 1 = 0)
    (hF_deriv_bound : ∀ s, t / 2 < s → s < t →
      ∀ z, |deriv (F s) z| ≤ CQd)
    (hF_deriv_holder : ∀ s, t / 2 < s → s < t →
      ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |deriv (F s) a - deriv (F s) b| ≤ HQd * |a - b| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable
      (fun s ↦ deriv (fun y ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x)
      volume 0 t := by sorry
