-- Prove2me | Theorems.hex_f3.hex_6b.Thm_Chemotaxis_Paper1_paper1_Lemma_2_5
-- name    : Chemotaxis.Paper1.paper1_Lemma_2_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:36:58.735621+00:00
-- url     : https://prove2.me/theorems/f36b6c28-3028-5ec6-9f02-827f674df298
-- title:
--   Conditional weighted $L^p$ estimate for the chemotactic signal gradient on the real line
-- statement:
--   Let $p>1$ be the integrability exponent, let $\gamma>0$ be the density exponent, and let $\ell>0$ and $\mu>0$ be the signal degradation and production coefficients, respectively. For each such choice there exist a threshold $\kappa_*>0$ and an estimate constant $C>0$ such that the following conditional result holds for every real $\kappa$ with $0\leq\kappa<\kappa_*$. The parameter $\kappa$ bounds both weight derivatives relative to the weight.
--
--   Let $u$ be any continuous real-valued density on $\mathbb R$ with $u(x)\geq 0$ for every $x\in\mathbb R$ and $|u(x)|\leq M$ for every $x\in\mathbb R$ for some finite $M$. Let $w$ be any positive, twice continuously differentiable weight on $\mathbb R$. Require that there exist positive constants $a$, $b_1$, and $b_2$ such that for every $x\in\mathbb R$ one has $w(x)\leq e^{-a|x|}$, $|w'(x)|\leq b_1w(x)$, and $|w''(x)|\leq b_2w(x)$. Here $a$ is a decay rate, $b_1$ and $b_2$ are relative derivative bounds, and primes denote ordinary derivatives. In addition, require the common bounds $|w'(x)|\leq\kappa w(x)$ and $|w''(x)|\leq\kappa w(x)$ for every $x\in\mathbb R$. Assume that $x\mapsto u(x)^{\gamma p}w(x)$ is Lebesgue integrable on $\mathbb R$.
--
--   Define the signal $v$ by the whole-line exponential convolution
--   $$
--   v(x)=\frac{\mu}{2\sqrt{\ell}}\int_{\mathbb R} e^{-\sqrt{\ell}|x-y|}u(y)^\gamma\,dy,
--   $$
--   where $x$ is the evaluation point, $y$ is the integration variable, and $dy$ denotes Lebesgue measure. Under these assumptions the two conclusions are as follows.
--
--   1. The function $x\mapsto |v'(x)|^p w(x)$ is Lebesgue integrable on $\mathbb R$.
--   2. With $dx$ denoting Lebesgue measure, the weighted estimate is
--   $$
--   \int_{\mathbb R}|v'(x)|^p w(x)\,dx
--   \leq C\int_{\mathbb R}u(x)^{\gamma p}w(x)\,dx.
--   $$
--
--   The estimate transfers weighted $L^p$ integrability from the signal source $u^\gamma$ to the spatial derivative of the signal. The same constant $C$ applies to every admissible density and weight and to every $\kappa$ below the threshold for the fixed values of $p$, $\gamma$, $\ell$, and $\mu$.
--
--   See also Shen (arXiv 2605.04401v1), Lemma 2.5, PDF p. 13.
-- source:
--   Chemotaxis/Paper1/WaveBarrierEstimates.lean, lines 164-166, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Chemotaxis

theorem Chemotaxis.Paper1.paper1_Lemma_2_5 : Lemma_2_5 := by sorry
