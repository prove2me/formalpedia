-- Prove2me | Theorems.hex_ff.hex_73.Thm_BOLDSelect_Balance_balance_conditions_optimal
-- name    : BOLDSelect.Balance.balance_conditions_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:31:46.762133+00:00
-- url     : https://prove2.me/theorems/ff730b6e-b5ce-5b3e-817a-f58ca401b533
-- title:
--   The balance conditions (5)–(6) imply optimality of the allocation
-- statement:
--   The balance conditions (5)–(6) of the source are sufficient for optimality in the allocation problem (2), for arbitrary sampling distributions.
--
--   Let $\mu_1,\dots,\mu_M$ be the true means, $x^*$ a designated best alternative, and $I_x(u;\mu_x)$ the rate function of alternative $x$ (with values in $[0,\infty]$). For an allocation $\gamma$ (with $\gamma_x\ge0$ and $\sum_x\gamma_x=1$) and $x\ne x^*$, let
--
--   $$
--   \Gamma_x(\gamma)=\inf_{u\in[\mu_x,\mu_{x^*}]}\ \gamma_{x^*}I_{x^*}(u;\mu_{x^*})+\gamma_xI_x(u;\mu_x)
--   $$
--
--   be the pairwise rate (4). Let $\alpha$ be an allocation, and for each $x\ne x^*$ let $u_x\in[\mu_x,\mu_{x^*}]$ attain the infimum defining $\Gamma_x(\alpha)$, with $0<I_x(u_x;\mu_x)<\infty$ and $I_{x^*}(u_x;\mu_{x^*})<\infty$. Suppose $\alpha$ satisfies
--
--   1. the total balance condition (5): $\displaystyle\sum_{x\ne x^*}\frac{I_{x^*}(u_x;\mu_{x^*})}{I_x(u_x;\mu_x)}=1$;
--   2. the individual balance conditions (6): $\Gamma_x(\alpha)=\Gamma_y(\alpha)$ for all $x,y\ne x^*$.
--
--   Then $\alpha$ solves the convex program (2): for every allocation $\beta$ with $\beta\ge0$ and $\sum_x\beta_x=1$,
--
--   $$
--   \min_{y\ne x^*}\Gamma_y(\beta)\le\min_{x\ne x^*}\Gamma_x(\alpha).
--   $$
--
--   The source (p. 3371, following Glynn and Juneja 2004) states that the KKT conditions of (2) "consist of two parts", the total balance condition (5) and the individual balance conditions (6), and that BOLD is designed to learn them. This theorem is the sufficiency direction: an allocation satisfying (5)–(6) is optimal. It holds without any differentiability, because each $\Gamma_x$ is an infimum of functions linear in the allocation.
--
--   **Formalization Note** $I_x(u;\mu_x)$ is `rateE Fam x u (μ x)` (the platform's rate function with values in $[0,\infty]$), allocations are real vectors embedded by `ENNReal.ofReal`, and the conclusion reads: for each $x\ne x^*$ there is $y\ne x^*$ with $\Gamma_y(\beta)\le\Gamma_x(\alpha)$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2) and equations (4)-(6), pp. 3369-3371 (KKT conditions of (2) are the total balance condition (5) and the individual balance conditions (6)).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory Finset Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem balance_conditions_optimal {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (xstar : Fin M) (α : Fin M → ℝ) (hα : ∀ x, 0 ≤ α x) (hα1 : ∑ x, α x = 1)
    (u : Fin M → ℝ) (hu : ∀ x, x ≠ xstar → u x ∈ Icc (μ x) (μ xstar))
    (hmin : ∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar),
      ENNReal.ofReal (α xstar) * rateE Fam xstar (u x) (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x (u x) (μ x) ≤
      ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x))
    (hpos : ∀ x, x ≠ xstar → 0 < rateE Fam x (u x) (μ x))
    (hfin : ∀ x, x ≠ xstar →
      rateE Fam x (u x) (μ x) ≠ ⊤ ∧ rateE Fam xstar (u x) (μ xstar) ≠ ⊤)
    (h5 : ∑ x ∈ univ.erase xstar,
      rateE Fam xstar (u x) (μ xstar) / rateE Fam x (u x) (μ x) = 1)
    (h6 : ∀ x y, x ≠ xstar → y ≠ xstar →
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x)) =
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α y) * rateE Fam y v (μ y)))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 ≤ β x) (hβ1 : ∑ x, β x = 1) (x : Fin M) (hx : x ≠ xstar) :
    ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x)) := by sorry

end BOLDSelect.Balance
