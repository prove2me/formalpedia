-- Prove2me | Theorems.hex_f2.hex_bc.Thm_BOLDSelect_Balance_bold_learns_gamma_optimal_allocation
-- name    : BOLDSelect.Balance.bold_learns_gamma_optimal_allocation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:23:05.817133+00:00
-- url     : https://prove2.me/theorems/f2bca279-190e-5108-b962-ca5db354a06e
-- title:
--   Gamma case: BOLD's sampling proportions converge to the optimal allocation
-- statement:
--   For gamma sampling distributions, BOLD learns the optimal static allocation itself: almost surely, the sampling proportions $N^n_x/n$ converge to an allocation $\alpha$ that is optimal for problem (2).
--
--   Let $M>2$ alternatives have gamma sampling distributions with known shapes $k_x>0$ and distinct means $\mu_x>0$; the case $k_x=1$ is the exponential family. Let $x^*$ be the alternative with the largest mean. Run the BOLD algorithm of Figure 1 with positive prior estimates on independent samples, and write $N^n_x$ for the number of samples of $x$ among the first $n$. For an allocation $\beta$ and $x\ne x^*$ write
--
--   $$
--   \Gamma_x(\beta)=\inf_{v\in[\mu_x,\mu_{x^*}]}\Big(\beta_{x^*}I_{x^*}(v;\mu_{x^*})+\beta_xI_x(v;\mu_x)\Big)
--   $$
--
--   for the pairwise rate (4). Then there is an allocation $\alpha$ such that:
--
--   1. $\alpha_x>0$ for every $x$ and $\sum_x\alpha_x=1$;
--   2. $\alpha$ is optimal for problem (2): for every allocation $\beta\ge0$ with $\sum_x\beta_x=1$ and every $x\ne x^*$ there is $y\ne x^*$ with $\Gamma_y(\beta)\le\Gamma_x(\alpha)$;
--   3. almost surely,
--   $$
--   \lim_{n\to\infty}\frac{N^n_x}{n}=\alpha_x\qquad\text{for every }x .
--   $$
--
--   The source summarises its main result as "BOLD learns the solution to (5)–(6), with probability 1, as $n\to\infty$" (p. 3372). For gamma families this theorem states that conclusion in its strongest form: the empirical allocation converges to an optimal allocation of the large-deviations problem. The optimal allocation is not assumed to exist; it is obtained as the limit of the BOLD sample paths.
--
--   **Formalization Note** The rate is `rateE Fam x v θ`, the $[0,\infty]$-valued rate function of the platform; `ObsArray` and `IsBOLD` model the independent observations and the BOLD rule; $N^n_x$ is `sampleCount`. The family is `gammaMeasure (k x) (k x / θ)` for $\theta>0$ (shape $k_x$, rate $k_x/\theta$, so mean $\theta$).
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), conditions (5)-(6), pp. 3370-3371; §4, 'BOLD learns the solution to (5)-(6), with probability 1', pp. 3372-3373; Theorems 1-4, pp. 3374-3375.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_gamma_optimal_allocation
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by sorry

end BOLDSelect.Balance
