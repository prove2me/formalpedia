-- Prove2me | Theorems.hex_df.hex_ae.Thm_Chemotaxis_Paper2_Lemma31Closure_supNorm_nonincr_core
-- name    : Chemotaxis.Paper2.Lemma31Closure.supNorm_nonincr_core
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:33.819432+00:00
-- url     : https://prove2.me/theorems/dfaea810-dcda-58ab-8570-e91e98d7233c
-- title:
--   Conditional monotonicity of the supremum norm of the density from a sign condition on the time derivative at maximum points, for the linear-flux chemotaxis system on the unit interval
-- statement:
--   Let $\alpha,\gamma,\mu,\nu>0$, $a,b\ge 0$, $\beta\ge 0$ and $\chi_0\in\mathbb R$ be fixed parameters. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Bigl(\frac{u\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. Here the chemotactic flux is linear in $u$. Let $T>0$. A pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$ and their first spatial derivatives vanish at $x=0$ and $x=1$.
--
--   3. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives $u_t$ and $v_t$, and these derivatives are jointly continuous on $(0,T)\times[0,1]$. The functions $u$ and $v$ are themselves jointly continuous on $(0,T)\times[0,1]$.
--
--   4. The two equations hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   5. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   For a function $f:[0,1]\to\mathbb R$ write $\|f\|_\infty=\sup_{x\in[0,1]}|f(x)|$. Let $(u,v)$ be a positive classical solution on $(0,T)$ of this system and assume the following condition.
--
--   $(\ast)$ For every $s\in(0,T)$ and every $x_*\in[0,1]$ with $u(s,x_*)=\max_{x\in[0,1]}u(s,x)$, the time derivative satisfies $u_t(s,x_*)\le 0$.
--
--   Then the supremum norm of $u$ is nonincreasing on $(0,T)$, that is,
--
--   $$
--   \|u(t_2,\cdot)\|_\infty\le\|u(t_1,\cdot)\|_\infty\qquad\text{whenever }0<t_1\le t_2<T .
--   $$
--
--   The result is a conditional implication. It reduces monotone decay of $t\mapsto\|u(t,\cdot)\|_\infty$ on $(0,T)$ to the pointwise condition $(\ast)$ that the density does not increase in time at any of its spatial maximum points, and it asserts nothing about whether $(\ast)$ holds for a given solution.
-- source:
--   Chemotaxis/Paper2/IntervalLemma31Closure.lean, lines 616-701, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

theorem Chemotaxis.Paper2.Lemma31Closure.supNorm_nonincr_core
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hub : ∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ xs ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u s) xs
          = sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) →
        deriv (fun r => intervalDomainLift (u r) xs) s ≤ 0) :
    SupNormNonincreasingOn intervalDomain u (Set.Ioo (0:ℝ) T) := by sorry
