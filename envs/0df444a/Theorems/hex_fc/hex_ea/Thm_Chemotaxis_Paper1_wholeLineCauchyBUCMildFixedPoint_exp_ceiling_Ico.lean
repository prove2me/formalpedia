-- Prove2me | Theorems.hex_fc.hex_ea.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Ico
-- name    : Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Ico
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:00.718085+00:00
-- url     : https://prove2.me/theorems/fcea430d-6f58-5a09-991d-1fc4e5eaf8f8
-- title:
--   Conditional exponential upper bound for the whole-line mild trajectory
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for chemotactic mobility, logistic saturation, and signal production, respectively, and assume the real chemotactic coefficient satisfies $\chi\le 0$. Take a strip height $M\ge 0$, a time horizon $T>0$, and a bounded uniformly continuous initial population $u_0$ on $\mathbb R$. Assume the supremum-norm contraction bound $|\chi|\frac{2}{\sqrt{4\pi}}L_J(2\sqrt T)+(1+L_f)T<1$, where $L_J$ and $L_f$ are the flux and logistic reaction Lipschitz bounds used at strip height $M$. Let $u$ be the fixed point of the globally truncated mild Cauchy map in the space of continuous trajectories on $[0,T]$ with values in the bounded uniformly continuous functions on $\mathbb R$, extended constantly in time outside $[0,T]$. Assume that for every time $t\in[0,T]$ and every position $x\in\mathbb R$, $0\le u(t,x)\le M$. Let $C\ge 1$ be a real constant such that $u_0(x)\le C$ for every $x\in\mathbb R$. The conditional bound is
--
--   $$
--   u(t,x)\le 1+(C-1)e^{-t}\qquad\text{for every }t\in[0,T)\text{ and every }x\in\mathbb R.
--   $$
--
--   This estimate supplies a spatially uniform upper envelope on the half-open time interval $[0,T)$ whose excess above the equilibrium level $1$ is $(C-1)e^{-t}$.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyLongTimeBound.lean, lines 386-519, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_7c.Def_Chemotaxis_Paper1_WholeLineCauchyLongTimeBound
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Ico
    (p : CMParams) (hχ : p.χ ≤ 0)
    {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hC : 1 ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x,
      (wholeLineBUCTrajectoryExtend hT.le
        (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x ≤
          wholeLineCauchyExpCeiling C t := by sorry
