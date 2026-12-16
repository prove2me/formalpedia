-- Prove2me | Theorems.hex_f9.hex_34.Thm_Chemotaxis_Paper1_paper1_Lemma_5_3
-- name    : Chemotaxis.Paper1.paper1_Lemma_5_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:45:10.750978+00:00
-- url     : https://prove2.me/theorems/f93489e8-9125-55e3-b35a-fcb2efe7c0b7
-- title:
--   Conditional weighted $L^2$ estimates for the difference of chemotactic signals
-- statement:
--   Fix real parameters $\gamma\ge 1$, $M\ge 1$, and $0<\eta<1$, where $\gamma$ is the exponent in the signal source, $M$ is a common upper bound, and $\eta$ is the exponential weight rate. Let $u_1,u_2\colon\mathbb R\to\mathbb R$ be continuous and bounded profiles satisfying $0\le u_i(x)\le M$ for every $x\in\mathbb R$ and each $i\in\{1,2\}$. This result is conditional on the Lebesgue integrability of $x\mapsto e^{2\eta x}|u_2(x)-u_1(x)|^2$ over $\mathbb R$. No boundary conditions are imposed.
--
--   For each spatial point $x\in\mathbb R$, define the signal difference $v$ by convolution with the exponential kernel with unit decay rate and unit source coefficient, with $y$ denoting the integration variable.
--   $$
--   v(x)=\frac12\int_{\mathbb R}e^{-|x-y|}\bigl(u_2(y)^\gamma-u_1(y)^\gamma\bigr)\,dy.
--   $$
--   Let $U(x)=e^{\eta x}(u_2(x)-u_1(x))$ and $V(x)=e^{\eta x}v(x)$ be the weighted profile and signal differences, respectively. Write $V'$ for the spatial derivative of $V$ and $|\cdot|$ for absolute value. The conclusions are as follows.
--
--   1. The weighted signal difference satisfies
--   $$
--   \int_{\mathbb R}|V(x)|^2\,dx\le\frac{\gamma^2 M^{2(\gamma-1)}}{(1-\eta)^2}\int_{\mathbb R}|U(x)|^2\,dx.
--   $$
--
--   2. The spatial derivative of the weighted signal difference satisfies
--   $$
--   \int_{\mathbb R}|V'(x)|^2\,dx\le\frac{\gamma^2 M^{2(\gamma-1)}}{1-\eta^2}\int_{\mathbb R}|U(x)|^2\,dx.
--   $$
--
--   The estimates control the squared $L^2(\mathbb R)$ norms of the weighted signal difference and its derivative by the squared $L^2(\mathbb R)$ norm of the weighted profile difference, with a separate constant for each estimate.
--
--   See also Shen (arXiv 2605.04401v1), Lemma 5.3, PDF p. 40.
-- source:
--   Chemotaxis/Paper1/WaveBarrierEstimates.lean, lines 172-174, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Chemotaxis

theorem Chemotaxis.Paper1.paper1_Lemma_5_3 : Lemma_5_3 := by sorry
