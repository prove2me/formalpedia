-- Prove2me | Theorems.hex_ea.hex_3f.Thm_BOLDSelect_Balance_bold_total_balance_rate_gaussian
-- name    : BOLDSelect.Balance.bold_total_balance_rate_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:41:04.306101+00:00
-- url     : https://prove2.me/theorems/ea3f3abf-0211-52e6-8a00-e8726649fd87
-- title:
--   Normal case: total balance at rate $|\Delta^t-1|=O(1/t)$
-- statement:
--   For normal sampling distributions, BOLD satisfies the total balance condition at rate $O(1/n)$. Once the leader is fixed and all sample sizes grow linearly, the statistic of (12) differs from $1$ by at most $C/n$.
--
--   Let every alternative $x$ have the normal family $F_x(\theta)=\mathcal N(\theta,\lambda_x^2)$ with $\lambda_x^2>0$. Let $x^0,x^1,\dots$ be a run of BOLD (Figure 1) on an observation path, with sample sizes $N^t_x$, sample means $\theta^t_x$, and solutions $u^t_{b,x}$ of (10). Suppose there are an alternative $b$, a constant $c>0$ and a time $n_0\ge1$ such that for every $t\ge n_0$:
--
--   1. $\arg\max_x\theta^t_x=\{b\}$;
--   2. $N^t_x\ge c\,t$ for every $x$.
--
--   Then there is a constant $C$ such that for all sufficiently large $t$,
--
--   $$
--   \left|\ \sum_{x\ne b}\frac{I_b(u^t_{b,x};\theta^t_b)}{I_x(u^t_{b,x};\theta^t_x)}-1\right|\le\frac{C}{t}.
--   $$
--
--   With $b=x^*$, this is Theorem 3 of the source (p. 3374, "$\lim_{n\to\infty}\sum_{x\ne x^*}I^n_{x^*}(u^n_{x^*,x})/I^n_x(u^n_{x^*,x})=1$") for normal sampling distributions, with an explicit rate. Under BOLD the hypotheses hold almost surely for large $t$. The source remarks (p. 3375) that in the normal case the total balance condition "has no explicit dependence on the sample means and thus is much more tractable": the statistic equals $(\lambda_b^2/(N_b)^2)\sum_{x\ne b}(N_x)^2/\lambda_x^2$.
--
--   **Formalization Note** The statement is deterministic (pathwise). The left side is `balanceSum`, which is finite here, so its `toReal` is taken. Variances are nonnegative reals `s x` with `s x ≠ 0`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Theorem 3, p. 3374; remark on the normal case (total balance (7) has no explicit dependence on the sample means), p. 3375; Figure 1 and condition (12), p. 3372; normal form (14), p. 3372

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_total_balance_rate_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (hX : IsBOLD Fam θ0 w xs)
    (b : Fin M) (c : ℝ) (hc : 0 < c) (n0 : ℕ) (hn0 : 1 ≤ n0)
    (hcond : ∀ t, n0 ≤ t → argmaxSet (sampleMean θ0 w xs t) = {b} ∧
      ∀ x, c * t ≤ sampleCount xs t x) :
    ∃ C : ℝ, ∀ᶠ t : ℕ in atTop,
      |(balanceSum Fam (sampleCount xs t) (sampleMean θ0 w xs t) b).toReal - 1| ≤ C / t := by sorry

end BOLDSelect.Balance
