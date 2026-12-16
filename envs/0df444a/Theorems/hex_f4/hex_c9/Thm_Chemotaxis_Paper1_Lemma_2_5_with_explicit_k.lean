-- Prove2me | Theorems.hex_f4.hex_c9.Thm_Chemotaxis_Paper1_Lemma_2_5_with_explicit_k
-- name    : Chemotaxis.Paper1.Lemma_2_5_with_explicit_k
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:01.559507+00:00
-- url     : https://prove2.me/theorems/f4c9e6f3-f39f-5783-a761-152087f67e66
-- title:
--   Conditional weighted integral estimate for the elliptic signal gradient
-- statement:
--   Let $w\colon\mathbb R\to\mathbb R$ be a twice continuously differentiable weight with $w(x)>0$ for every $x$. Assume there exist positive constants $a,b,d$ such that $w(x)\le e^{-a|x|}$, $|w'(x)|\le b\,w(x)$, and $|w''(x)|\le d\,w(x)$ for every $x\in\mathbb R$, where primes denote spatial derivatives. Let $\ell>0$ be the elliptic decay parameter, $\mu>0$ the source coefficient, $p\ge 1$ the real integrability exponent, and $\gamma>0$ the source power. Choose a real $k$ with $0\le k<\sqrt{\ell}$ and assume $|w'(z)|\le k\,w(z)$ for every $z\in\mathbb R$. Let $u\colon\mathbb R\to\mathbb R$ be continuous, bounded, and pointwise nonnegative, and assume that $u^{\gamma p}w$ is Lebesgue integrable on $\mathbb R$. Define $V(x)=\frac{\mu}{2\sqrt{\ell}}\int_{\mathbb R}e^{-\sqrt{\ell}|x-y|}u(y)^\gamma\,dy$, with $y$ the integration variable. Conditional on these assumptions, the conclusions are as follows.
--
--   1. The function $x\mapsto |V'(x)|^p w(x)$ is Lebesgue integrable on $\mathbb R$.
--
--   2. Its integral satisfies
--   $$
--   \int_{\mathbb R}|V'(x)|^p w(x)\,dx
--   \le
--   (\sqrt{\ell})^p\left(\frac{\mu}{2\sqrt{\ell}}\right)^p
--   \left(\frac{2}{\sqrt{\ell}}\right)^{p-1}
--   \frac{2}{\sqrt{\ell}-k}
--   \int_{\mathbb R}u(x)^{\gamma p}w(x)\,dx.
--   $$
--
--   This estimate transfers weighted integrability from the powered source to the signal gradient and quantifies the dependence on the gap $\sqrt{\ell}-k$ between the kernel decay rate and the relative slope bound for the weight.
-- source:
--   Chemotaxis/Paper1/Lemma25Estimates.lean, lines 501-709, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.Lemma_2_5_with_explicit_k
    (psi : ExponentialWeight) {pExp gamma l mu k : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 1 ≤ pExp)
    (hgamma : 0 < gamma) (hk_nn : 0 ≤ k)
    (hk_lt : k < Real.sqrt l)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (hu_nn : ∀ y, 0 ≤ u y)
    (hint_hyp :
      Integrable
        (fun x : ℝ => ((u x) ^ gamma) ^ pExp * psi.weight x)) :
    Integrable
      (fun x : ℝ =>
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
          psi.weight x) ∧
    ∫ x : ℝ,
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
          psi.weight x ≤
      ((Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
            (2 / Real.sqrt l) ^ (pExp - 1) *
            (2 / (Real.sqrt l - k)))) *
        ∫ x : ℝ, ((u x) ^ gamma) ^ pExp * psi.weight x := by sorry
