-- Prove2me | Theorems.hex_e6.hex_1f.Thm_BOLDSelect_Balance_normal_optimal_allocation_fastest_pics
-- name    : BOLDSelect.Balance.normal_optimal_allocation_fastest_pics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:51:01.825925+00:00
-- url     : https://prove2.me/theorems/e61facaa-4d38-56dc-bb5a-784792eadef8
-- title:
--   Normal: the solution of (7)-(8) gives the fastest PICS decay among allocations $N/n\to\beta$
-- statement:
--   **Normal case: the allocation solving (7)–(8) gives the fastest decay of the probability of incorrect selection.**
--
--   Suppose the observations are normal: $W_{z,k}\sim\mathcal N(\mu_z,\lambda_z^2)$ with known variances $\lambda_z^2>0$, all mutually independent. Suppose $x^*$ is the unique best alternative and there is at least one $x\ne x^*$. Let $\alpha$ be a positive allocation ($\alpha_z>0$, $\sum_z\alpha_z=1$) satisfying the normal optimality conditions
--   $$\frac{\alpha_{x^*}^2}{\lambda_{x^*}^2}=\sum_{x\ne x^*}\frac{\alpha_x^2}{\lambda_x^2}\quad(7),\qquad \frac{(\mu_x-\mu_{x^*})^2}{\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x}=\frac{(\mu_y-\mu_{x^*})^2}{\lambda_{x^*}^2/\alpha_{x^*}+\lambda_y^2/\alpha_y}\quad(8).$$
--   Let $\beta$ be any other positive allocation. Consider deterministic sample-size sequences $N^n$ with $N^n_z/n\to\alpha_z$ and $N'^n$ with $N'^n_z/n\to\beta_z$. Then:
--
--   1. Under $N$, $-\frac1n\log P(\mathrm{IS}_n)\to\Gamma(\alpha;\mu)=\min_{x\ne x^*}\Gamma_x(\alpha)$.
--   2. Under $N'$, $-\frac1n\log P(\mathrm{IS}'_n)\to\Gamma(\beta;\mu)=\min_{x\ne x^*}\Gamma_x(\beta)$.
--   3. $\Gamma(\beta;\mu)\le\Gamma(\alpha;\mu)$.
--
--   Here $\Gamma_x(\alpha)=\frac{(\mu_{x^*}-\mu_x)^2}{2(\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x)}$ and $\mathrm{IS}_n=\{\exists x\ne x^*:\theta^n_{x^*}<\theta^n_x\}$.
--
--   In other words, the solution $\alpha^*$ of (7)–(8) is the optimal static allocation of the convex program (2). Its rate is not only the optimal value of the program; it is the best attainable exponential decay rate of the probability of incorrect selection, for every allocation whose proportions converge. This is the interpretation of (2) on p. 3370, and it is the allocation that BOLD learns (`bold_learns_normal_optimal_allocation`).
--
--   **Formalization Note.** The variances are `s z` $=\lambda_z^2$, `Fam z θ = gaussianReal θ (s z)`, and minima over $x\ne x^*$ are infima over the subtype `{x // x ≠ xstar}`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, pp. 3369-3371: eq. (1), the convex program (2) whose solution α* is the optimal static allocation, Γ(α; μ) = min_x Γ_x, and the normal optimality conditions (7)-(8)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem normal_optimal_allocation_fastest_pics {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar) (hne : ∃ x, x ≠ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (h7 : α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ))
    (h8 : ∀ x y, x ≠ xstar → y ≠ xstar →
      (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
      (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (N N' : Fin M → ℕ → ℕ)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x)))
    (hN' : ∀ x, Tendsto (fun n : ℕ => (N' x n : ℝ) / n) atTop (𝓝 (β x))) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n <
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar}, (μ xstar - μ x) ^ 2 /
        (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)))) ∧
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N' xstar n), W xstar k ω) / N' xstar n <
          (∑ k ∈ Finset.range (N' x n), W x k ω) / N' x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar}, (μ xstar - μ x) ^ 2 /
        (2 * ((s xstar : ℝ) / β xstar + (s x : ℝ) / β x)))) ∧
    (⨅ x : {x : Fin M // x ≠ xstar}, (μ xstar - μ x) ^ 2 /
        (2 * ((s xstar : ℝ) / β xstar + (s x : ℝ) / β x))) ≤
      ⨅ x : {x : Fin M // x ≠ xstar}, (μ xstar - μ x) ^ 2 /
        (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)) := by sorry

end BOLDSelect.Balance
