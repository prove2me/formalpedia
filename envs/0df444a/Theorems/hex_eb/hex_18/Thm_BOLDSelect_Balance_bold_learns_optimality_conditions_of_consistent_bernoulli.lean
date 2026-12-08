-- Prove2me | Theorems.hex_eb.hex_18.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_of_consistent_bernoulli
-- name    : BOLDSelect.Balance.bold_learns_optimality_conditions_of_consistent_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:11:13.21413+00:00
-- url     : https://prove2.me/theorems/eb18342f-b7a6-578f-98db-4620847848c6
-- title:
--   Bernoulli BOLD learns the optimality conditions along a consistent run (Theorems 3 and 4)
-- statement:
--   Theorems 3 and 4 of the paper for Bernoulli outputs, along a single consistent run: BOLD learns the large-deviations optimality conditions.
--
--   Let there be $M>2$ alternatives with Bernoulli outputs, so that $I(u;\theta)=u\log\frac{u}{\theta}+(1-u)\log\frac{1-u}{1-\theta}$, with distinct true means $0<\mu_x<1$; let $x^*$ be the alternative with the strictly largest mean. Fix one sample path and assume:
--
--   1. along the path, the running averages of the observations of each alternative converge to its mean, $\frac1k\sum_{j<k}W^j_x\to\mu_x$;
--   2. $x^0,x^1,\dots$ is a run of BOLD (Figure 1), started from an arbitrary $\theta^0$, in which every alternative is sampled infinitely often (consistency, the conclusion of Theorem 1).
--
--   Then both optimality conditions hold asymptotically:
--
--   1. the total balance condition (5):
--   $$
--   \sum_{x\neq x^*}\frac{I\big(\bar u^n_{x^*,x};\theta^n_{x^*}\big)}{I\big(\bar u^n_{x^*,x};\theta^n_x\big)}\longrightarrow1;
--   $$
--   2. the individual balance conditions (6): for all $y,z\neq x^*$,
--   $$
--   \frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}\longrightarrow1 .
--   $$
--
--   Here $\bar u^n_{x^*,x}$ solves (10) for the current sample sizes $N^n$ and sample means $\theta^n$, and $\Gamma^n_{x^*,x}=N^n_{x^*}I(\bar u^n_{x^*,x};\theta^n_{x^*})+N^n_xI(\bar u^n_{x^*,x};\theta^n_x)$. This is the pathwise content of the paper's conclusion that BOLD learns the solution of the optimality conditions, for a family outside the parameter-space convention (a sample mean can equal $0$ or $1$).
--
--   **Formalization Note** The balance sum and $\Gamma$ are $[0,\infty]$-valued (`balanceSum`, `gammaRate`), with limits in the order topology. The family is $\theta\mapsto(1-p)\delta_0+p\,\delta_1$ with $p=\max(0,\min(1,\theta))$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorems 3 and 4, pp. 3374-3375 (total balance (5), individual balance (6)); Figure 1 (BOLD algorithm), p. 3372; Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_optimality_conditions_of_consistent_bernoulli
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x ∧ μ x < 1)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (w : Fin M → ℕ → ℝ)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    Tendsto (fun n => balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar) atTop
        (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n => gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar y /
          gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar z) atTop (𝓝 1) := by sorry

end BOLDSelect.Balance
