-- Prove2me | Theorems.hex_f2.hex_ef.Thm_BOLDSelect_Balance_bold_learns_normal_optimal_allocation
-- name    : BOLDSelect.Balance.bold_learns_normal_optimal_allocation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:10:52.759212+00:00
-- url     : https://prove2.me/theorems/f2ef9738-c353-5f25-8f78-0694a26b51e7
-- title:
--   Normal case: BOLD's sampling proportions converge to the optimal allocation
-- statement:
--   For normal sampling distributions, BOLD learns the optimal static allocation itself: almost surely, the sampling proportions $N^n_x/n$ converge to the unique allocation $\alpha$ solving the optimality conditions (7)–(8).
--
--   Let $M>2$ alternatives have normal sampling distributions $N(\mu_x,\lambda_x^2)$ with $\lambda_x^2>0$ and distinct means, and let $x^*$ be the alternative with the largest mean. Run the BOLD algorithm of Figure 1 on independent samples. Write $N^n_x$ for the number of samples of $x$ among the first $n$. Then there is an allocation $\alpha$ with $\alpha_x>0$ and $\sum_x\alpha_x=1$ satisfying the total balance condition (7),
--
--   $$
--   \Big(\frac{\alpha_{x^*}}{\lambda_{x^*}}\Big)^2=\sum_{x\ne x^*}\Big(\frac{\alpha_x}{\lambda_x}\Big)^2 ,
--   $$
--
--   and the individual balance conditions (8),
--
--   $$
--   \frac{(\mu_x-\mu_{x^*})^2}{\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x}=\frac{(\mu_y-\mu_{x^*})^2}{\lambda_{x^*}^2/\alpha_{x^*}+\lambda_y^2/\alpha_y}\qquad(x,y\ne x^*),
--   $$
--
--   such that, almost surely,
--
--   $$
--   \lim_{n\to\infty}\frac{N^n_x}{n}=\alpha_x\qquad\text{for every }x .
--   $$
--
--   The source summarises its main result as "BOLD learns the solution to (5)–(6), with probability 1, as $n\to\infty$" (p. 3372), and describes the goal as an algorithm that "can provably learn" the optimal static allocation (p. 3373). In the normal case, where (5)–(6) become (7)–(8), this theorem states that conclusion in its strongest form. The empirical allocation converges to the optimal allocation, which exists and is unique. Existence is not assumed: the limit is obtained from the BOLD sample paths.
--
--   **Formalization Note** The variances $\lambda_x^2$ are `s x : ℝ≥0`; `ObsArray` and `IsBOLD` are the platform's model of independent observations and of the BOLD rule; $N^n_x$ is `sampleCount`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, equations (7)-(8), p. 3371; §4, 'BOLD learns the solution to (5)-(6), with probability 1', p. 3372-3373, Theorems 2-4, pp. 3374-3375.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_01.hex_2a.Thm_BOLDSelect_Balance_bold_learns_normal_optimality_conditions
import Theorems.hex_47.hex_7c.Thm_BOLDSelect_Balance_bold_sample_sizes_same_order_gaussian
import Theorems.hex_b9.hex_93.Thm_BOLDSelect_Balance_bold_consistency_gaussian
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum
import Theorems.hex_07.hex_c1.Thm_BOLDSelect_Balance_normal_balance_solution_unique


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_normal_optimal_allocation
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ) ∧
      (∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
        (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y)) ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by sorry

end BOLDSelect.Balance
