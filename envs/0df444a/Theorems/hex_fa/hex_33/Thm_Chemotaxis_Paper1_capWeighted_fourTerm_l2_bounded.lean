-- Prove2me | Theorems.hex_fa.hex_33.Thm_Chemotaxis_Paper1_capWeighted_fourTerm_l2_bounded
-- name    : Chemotaxis.Paper1.capWeighted_fourTerm_l2_bounded
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:26:00.778101+00:00
-- url     : https://prove2.me/theorems/fa33dc7a-97e8-530d-8be3-ad7f47b87256
-- title:
--   Cap-weighted square-integral bound from four pointwise terms
-- statement:
--   Let $\eta,R\in\mathbb R$ be the exponential rate and cap parameter, with no sign restriction, and set $w(x)=e^{2\eta x}/(1+e^{2\eta(x-R)})$ for $x\in\mathbb R$. Let $f$ be a continuous real function on $\mathbb R$. For each $j\in\{1,2,3,4\}$, let $q_j$ be a real function on $\mathbb R$ and $C_j\ge 0$ its coefficient. Assume that each $w|q_j|^2$ is Lebesgue integrable on $\mathbb R$ and that $|f(x)|\le\sum_{j=1}^4 C_j|q_j(x)|$ for every $x\in\mathbb R$.
--
--   1. The function $(\sqrt w\,f)^2$ is Lebesgue integrable on $\mathbb R$.
--   2. Its integral satisfies
--   $$
--   \int_{\mathbb R}\bigl(\sqrt{w(x)}\,f(x)\bigr)^2\,dx\le 4\sum_{j=1}^4 C_j^2\int_{\mathbb R}w(x)|q_j(x)|^2\,dx.
--   $$
--
--   This estimate converts a four-term pointwise domination into a weighted quadratic bound for the dominated function.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityMatchedFluxDQ.lean, lines 365-522, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_31.hex_30.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCap
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem Chemotaxis.Paper1.capWeighted_fourTerm_l2_bounded
    {eta R C1 C2 C3 C4 : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    {out q1 q2 q3 q4 : ℝ → ℝ}
    (hout : Continuous out)
    (hq1 : Integrable (fun x => capWeight eta R x * |q1 x| ^ 2))
    (hq2 : Integrable (fun x => capWeight eta R x * |q2 x| ^ 2))
    (hq3 : Integrable (fun x => capWeight eta R x * |q3 x| ^ 2))
    (hq4 : Integrable (fun x => capWeight eta R x * |q4 x| ^ 2))
    (hpoint : ∀ x, |out x| ≤
      C1 * |q1 x| + C2 * |q2 x| + C3 * |q3 x| + C4 * |q4 x|) :
    Integrable (fun x => (capWeightSqrt eta R x * out x) ^ 2) ∧
      (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) ≤
        4 * (C1 ^ 2 * (∫ x : ℝ, capWeight eta R x * |q1 x| ^ 2) +
          C2 ^ 2 * (∫ x : ℝ, capWeight eta R x * |q2 x| ^ 2) +
          C3 ^ 2 * (∫ x : ℝ, capWeight eta R x * |q3 x| ^ 2) +
          C4 ^ 2 * (∫ x : ℝ, capWeight eta R x * |q4 x| ^ 2)) := by sorry
