-- Prove2me | Theorems.hex_e9.hex_40.Thm_PriorAgnosticAgg_table5_profiles
-- name    : PriorAgnosticAgg.table5_profiles
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:22:49.845401+00:00
-- url     : https://prove2.me/theorems/e940de66-662f-529e-9466-bfc521390983
-- title:
--   Eqn. (10): profile probabilities and omniscient forecasts of the Table 5 structures
-- statement:
--   The proof of Theorem 5.1 uses the two binary-signal structures of Table 5 (with $r=\sqrt5$). In each, both experts receive conditionally independent copies of the signal $s\in\{s_L,s_H\}$.
--   1. $\pi_A$: $\Theta_A=\{\tfrac{3-r}{4},1\}$, $\Pr[\theta=1]=\tfrac{3-r}{2}$, $\Pr[s_H\mid\theta_1]=\tfrac{3-r}{4}$ and $\Pr[s_H\mid1]=1$.
--   2. $\pi_B$: $\Theta_B=\{0,\tfrac{1+r}{4}\}$, $\Pr[\theta=\theta_2]=\tfrac{r-1}{2}$, $\Pr[s_H\mid0]=0$ and $\Pr[s_H\mid\theta_2]=\tfrac{1+r}{4}$.
--
--   Then, as stated in Eqn. (10), under both $\pi_A\circ\pi_A$ and $\pi_B\circ\pi_B$
--   $$\Pr[x_L,x_L]=\Pr[x_H,x_H]=\frac{1+\sqrt5}{8},\qquad \Pr[x_L,x_H]=\Pr[x_H,x_L]=\frac{3-\sqrt5}{8}.$$
--   The omniscient forecasts are
--   $$f^{\mathrm{Bayes}}_{\pi_A\circ\pi_A}(x)=\begin{cases}\tfrac{15-5\sqrt5}{4}&x=(x_H,x_H)\\ \tfrac{3-\sqrt5}{4}&\text{otherwise}\end{cases},\qquad f^{\mathrm{Bayes}}_{\pi_B\circ\pi_B}(x)=\begin{cases}\tfrac{5\sqrt5-11}{4}&x=(x_L,x_L)\\ \tfrac{1+\sqrt5}{4}&\text{otherwise.}\end{cases}$$
--
--   These are the inputs to the best-response computation that yields the lower bound $\frac{5\sqrt5-11}{8}$ of Theorem 5.1.
--
--   **Formalization Note** Probabilities and forecasts are written with the signal likelihoods `lik` and the weighted average `wavg` of the two states. By symmetry, the profile $(x_H,x_L)$ has the same probability and forecast as $(x_L,x_H)$.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 5.1, Table 5 and Eqn. (10), pp. 21-22

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem table5_profiles :
    let r := Real.sqrt 5
    (1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) false + (3 - r) / 2 * lik (1) false * lik (1) false = (1 + r) / 8 ∧
    wavg ((1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) false) ((3 - r) / 2 * lik (1) false * lik (1) false) ((3 - r) / 4) (1) = (3 - r) / 4 ∧
    (1 - (3 - r) / 2) * lik ((3 - r) / 4) true * lik ((3 - r) / 4) true + (3 - r) / 2 * lik (1) true * lik (1) true = (1 + r) / 8 ∧
    wavg ((1 - (3 - r) / 2) * lik ((3 - r) / 4) true * lik ((3 - r) / 4) true) ((3 - r) / 2 * lik (1) true * lik (1) true) ((3 - r) / 4) (1) = (15 - 5 * r) / 4 ∧
    (1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) true + (3 - r) / 2 * lik (1) false * lik (1) true = (3 - r) / 8 ∧
    wavg ((1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) true) ((3 - r) / 2 * lik (1) false * lik (1) true) ((3 - r) / 4) (1) = (3 - r) / 4 ∧
    (1 - (r - 1) / 2) * lik (0) false * lik (0) false + (r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) false = (1 + r) / 8 ∧
    wavg ((1 - (r - 1) / 2) * lik (0) false * lik (0) false) ((r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) false) (0) ((1 + r) / 4) = (5 * r - 11) / 4 ∧
    (1 - (r - 1) / 2) * lik (0) true * lik (0) true + (r - 1) / 2 * lik ((1 + r) / 4) true * lik ((1 + r) / 4) true = (1 + r) / 8 ∧
    wavg ((1 - (r - 1) / 2) * lik (0) true * lik (0) true) ((r - 1) / 2 * lik ((1 + r) / 4) true * lik ((1 + r) / 4) true) (0) ((1 + r) / 4) = (1 + r) / 4 ∧
    (1 - (r - 1) / 2) * lik (0) false * lik (0) true + (r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) true = (3 - r) / 8 ∧
    wavg ((1 - (r - 1) / 2) * lik (0) false * lik (0) true) ((r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) true) (0) ((1 + r) / 4) = (1 + r) / 4 := by sorry
end PriorAgnosticAgg
