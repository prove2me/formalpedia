-- Prove2me | Theorems.hex_e2.hex_d4.Thm_Chemotaxis_Paper1_Theorem_1_1_holds
-- name    : Chemotaxis.Paper1.Theorem_1_1.holds
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:45:09.783828+00:00
-- url     : https://prove2.me/theorems/e2d404db-8df9-54dc-ab98-f087b4734c64
-- title:
--   Existence, pointwise bounds, and right-tail asymptotics of chemotaxis traveling waves
-- statement:
--   Let $m,\alpha,\gamma,\chi\in\mathbb R$, with $m\ge 1$, $\alpha\ge 1$, and $\gamma\ge 1$. Here $m$ is the exponent in the chemotactic flux, $\alpha$ is the exponent in the logistic reaction factor, $\gamma$ is the exponent in the production term for the chemical signal, and $\chi$ is the chemotactic coefficient. A traveling wave of speed $c>0$ consists of a density profile $U$ and a signal profile $V$, both real-valued on $\mathbb R$, with $U(x)>0$ for every traveling coordinate $x\in\mathbb R$. With primes denoting differentiation in $x$, the profiles satisfy
--
--   $$
--   \begin{aligned}
--   U''+cU'-\chi(U^mV')'+U(1-U^\alpha)&=0,\\
--   V''-V+U^\gamma&=0
--   \end{aligned}
--   \qquad \text{on }\mathbb R,
--   \qquad
--   \lim_{x\to-\infty}(U(x),V(x))=(1,1),
--   \qquad
--   \lim_{x\to+\infty}(U(x),V(x))=(0,0).
--   $$
--
--   For the speeds below, let $\kappa(c)=(c-\sqrt{c^2-4})/2$ be the exponential decay rate. In each regime, for every eligible speed there is a pair of profiles with the stated pointwise properties for which the following limit holds for every real $\kappa_1$ in the indicated range.
--
--   $$
--   \lim_{x\to+\infty}e^{(\kappa_1-\kappa(c))x}
--   \left(\frac{U(x)}{e^{-\kappa(c)x}}-1\right)=0
--   \quad\text{whenever}\quad
--   \kappa(c)<\kappa_1<\min\left\{(1+\alpha)\kappa(c),\,m\kappa(c)+\tfrac12,\,1\right\}.
--   $$
--
--   1. If $\alpha\le m+\gamma-1$ and $\chi\le 0$, set $D=m\gamma|\chi|+\gamma^2|\chi|+\gamma^2$, where $|\chi|$ is the absolute value of $\chi$. For every real speed $c>\max\{m+1/m,\sqrt D+1/\sqrt D\}$, there exists a traveling wave with $U'(x)\le 0$ and $V'(x)\le 0$ for every $x\in\mathbb R$, and with the pointwise bound
--
--   $$
--   0<U(x)<\max\{1,e^{-\kappa(c)x}\}
--   \qquad\text{for every }x\in\mathbb R.
--   $$
--
--   2. If $\alpha=m+\gamma-1$ and $0\le\chi<\min\{\tfrac12,\chi_*\}$, where $\chi_*=\min\{1,(2m+2\gamma)/(m^2+m+2\gamma)\}$, then for every real speed $c>2$ there exists a traveling wave with the pointwise bound
--
--   $$
--   0<U(x)<\min\left\{\left(\frac{1}{1-\chi}\right)^{1/\alpha},e^{-\kappa(c)x}\right\}
--   \qquad\text{for every }x\in\mathbb R.
--   $$
--
--   The theorem gives a sufficient speed range for existence in each parameter regime. It ensures that the same wave satisfies the pointwise density bound and all the admissible right-tail estimates, with monotonicity of both profiles asserted in the first regime only.
--
--   See also Shen (arXiv 2605.04401v1), Theorem 1.1, PDF p. 7.
-- source:
--   Chemotaxis/Paper1/Theorem11TravelingWaves.lean, lines 11-27, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Chemotaxis

theorem Chemotaxis.Paper1.Theorem_1_1.holds : Theorem_1_1 := by sorry
