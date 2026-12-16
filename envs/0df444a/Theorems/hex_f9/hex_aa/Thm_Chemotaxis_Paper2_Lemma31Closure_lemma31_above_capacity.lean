-- Prove2me | Theorems.hex_f9.hex_aa.Thm_Chemotaxis_Paper2_Lemma31Closure_lemma31_above_capacity
-- name    : Chemotaxis.Paper2.Lemma31Closure.lemma31_above_capacity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:05:06.740841+00:00
-- url     : https://prove2.me/theorems/f9aa8650-900e-5e8b-8bfa-00be17b05af6
-- title:
--   Conditional supremum-norm monotonicity up to a time above carrying capacity
-- statement:
--   Fix model parameters with a positive integer dimension parameter $N$, positive real parameters $\alpha,\gamma,m,\mu,\nu$, and a nonnegative sensitivity exponent $\beta$. This result is conditional on $\chi_0\le0$ for the real chemotactic coefficient and on $a>0$ and $b>0$ for the logistic growth and damping coefficients. Let $T>0$ and let $(u,v)$ be a classical solution on $(0,T)$ and $I=[0,1]$. The population density $u$ is strictly positive and the chemical concentration $v$ is nonnegative at every point of $I$ for every time in $(0,T)$. The interior equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u v_x/(1+v)^\beta\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, with homogeneous Neumann conditions $u_x=v_x=0$ at both endpoints. Subscripts denote partial derivatives. The exponent $\alpha$ controls logistic damping, $\gamma$ is the chemical production exponent, and $\mu,\nu$ are the chemical decay and production coefficients.
--
--   Write $Q(t)=\sup_{x\in I}|u(t,x)|$ for the spatial supremum norm at time $t$. For every real $t_0$ with $0<t_0<T$, if $Q(t_0)$ strictly exceeds the carrying capacity $(a/b)^{1/\alpha}$, then $Q$ is nonincreasing on $(0,t_0]$.
--
--   $$
--   (a/b)^{1/\alpha}<Q(t_0)
--   \quad\Longrightarrow\quad
--   Q(t_2)\le Q(t_1)\quad\text{for all }0<t_1\le t_2\le t_0.
--   $$
--
--   The result uses a threshold test at the single time $t_0$ to give a norm comparison for every ordered pair of positive times up to and including $t_0$.
-- source:
--   Chemotaxis/Paper2/IntervalLemma31Closure.lean, lines 725-916, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Set Filter Topology
open Chemotaxis

theorem Chemotaxis.Paper2.Lemma31Closure.lemma31_above_capacity
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {T : ℝ} (hT : 0 < T) {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ < T)
    (hsup : (p.a / p.b) ^ (1 / p.α) < intervalDomain.supNorm (u t₀)) :
    SupNormNonincreasingOn intervalDomain u (Set.Ioc (0 : ℝ) t₀) := by sorry
