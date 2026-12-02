-- Prove2me | Theorems.hex_f3.hex_ab.Thm_BOLDSelect_Balance_pics_rate_eq_min_pairwise
-- name    : BOLDSelect.Balance.pics_rate_eq_min_pairwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:21:57.684451+00:00
-- url     : https://prove2.me/theorems/f3ab4edc-206c-5955-8bc3-7dd22ecd5aea
-- title:
--   Incorrect-selection probability decays at the slowest pairwise rate
-- statement:
--   The probability of incorrect selection decays at the slowest pairwise rate (the principle of the largest term behind $\Gamma(\alpha)=\min_{x\ne x^*}\Gamma_x$).
--
--   Let $\iota$ be a finite nonempty index set (the alternatives $x\ne x^*$). For each $x\in\iota$ let $p_x(n)>0$ be the probability of the pairwise error event at sample size $n$, and let $P(n)$ be the probability of incorrect selection. Suppose that for all large $n$
--
--   $$
--   \max_{x\in\iota}p_x(n)\;\le\;P(n)\;\le\;\sum_{x\in\iota}p_x(n),
--   $$
--
--   and that each pairwise probability decays exponentially at rate $r_x$:
--
--   $$
--   \lim_{n\to\infty}-\frac1n\log p_x(n)=r_x .
--   $$
--
--   Then
--
--   $$
--   \lim_{n\to\infty}-\frac1n\log P(n)=\min_{x\in\iota}r_x .
--   $$
--
--   In the source (p. 3369), the probability of incorrect selection is $P(x^{*,n}\ne x^*)$ and $p_x(n)=P(\theta^n_{x^*}<\theta^n_x)$. The bounds above hold because an incorrect selection requires some $x\ne x^*$ to beat $x^*$ (union bound), and each such event causes one. The lemma is the step "$\Gamma(\alpha)=\min_{x\ne x^*}\Gamma_x(\alpha_{x^*},\alpha_x;\mu)$" in (1)–(3): the overall error probability is governed by the slowest rate among the pairwise comparisons.
--
--   **Formalization Note** The bounds and the positivity of $p_x(n)$ are required only eventually. The minimum is written as the infimum $\bigsqcap_x r_x$ over the finite type $\iota$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, eqs. (1) and (3), p. 3369: Gamma(alpha; mu) = min over x != x* of Gamma_x (Glynn and Juneja 2004).

import Mathlib

open Finset Filter Topology

namespace BOLDSelect.Balance

theorem pics_rate_eq_min_pairwise {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℕ → ℝ)
    (P : ℕ → ℝ) (r : ι → ℝ)
    (hp : ∀ x, ∀ᶠ n in atTop, 0 < p x n)
    (hlow : ∀ x, ∀ᶠ n in atTop, p x n ≤ P n)
    (hup : ∀ᶠ n in atTop, P n ≤ ∑ x, p x n)
    (hr : ∀ x, Tendsto (fun n : ℕ => -Real.log (p x n) / n) atTop (𝓝 (r x))) :
    Tendsto (fun n : ℕ => -Real.log (P n) / n) atTop (𝓝 (⨅ x, r x)) := by sorry

end BOLDSelect.Balance
