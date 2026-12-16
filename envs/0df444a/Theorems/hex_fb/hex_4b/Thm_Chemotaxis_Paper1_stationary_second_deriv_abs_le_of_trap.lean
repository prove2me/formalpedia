-- Prove2me | Theorems.hex_fb.hex_4b.Thm_Chemotaxis_Paper1_stationary_second_deriv_abs_le_of_trap
-- name    : Chemotaxis.Paper1.stationary_second_deriv_abs_le_of_trap
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:18.600893+00:00
-- url     : https://prove2.me/theorems/fb4b4f27-eda4-50c3-9163-c3457d3e2b88
-- title:
--   Conditional second-derivative bound for a trapped stationary profile
-- statement:
--   Let $U\colon\mathbb R\to\mathbb R$ be differentiable, let $c\in\mathbb R$ be the wave speed parameter, and let $\kappa\in\mathbb R$ and $M>0$ be the profile trap parameters. Assume that $U$ lies in the prescribed wave trap with parameters $\kappa$ and $M$ and is nonincreasing, meaning $U(x)\ge U(y)$ whenever $x\le y$. The pointwise bounds defining the underlying trap are not supplied. Let $\chi\in\mathbb R$ be the chemotactic sensitivity, and let $m,\alpha,\gamma\ge1$ be the real exponents for chemotactic mobility, logistic saturation, and elliptic production, respectively. Write $V$ for the frozen elliptic response to $U$, whose defining conditions are not supplied. Assume that the stationary identity $U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0$ holds at every point of the real line, with primes denoting spatial derivative quantities. Under these conditions,
--
--   $$
--   |U''(x)|\le\bigl(|c|+|\chi|\,|m|\,M^{m-1}M^\gamma\bigr)|U'(x)|+\bigl(|\chi|M^{m-1}(M^\gamma+M^\gamma)+(1+M^\alpha)\bigr)|U(x)|\qquad\text{for every }x\in\mathbb R.
--   $$
--
--   The result gives pointwise control of the stationary second-derivative quantity in terms of the profile and its first derivative. The displayed coefficients depend on the speed, the system parameters, and $M$.
-- source:
--   Chemotaxis/Paper1/WaveTrapProps.lean, lines 233-424, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.stationary_second_deriv_abs_le_of_trap
    {p : CMParams} {c κ M : ℝ} {U : ℝ → ℝ}
    (hM : 0 < M)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hU_diff : Differentiable ℝ U) :
    ∀ x,
      |deriv (deriv U) x| ≤
        (|c| + |p.χ| * |p.m| * M ^ (p.m - 1) * M ^ p.γ) *
            |deriv U x| +
          (|p.χ| * M ^ (p.m - 1) * (M ^ p.γ + M ^ p.γ) +
              (1 + M ^ p.α)) *
            |U x| := by sorry
