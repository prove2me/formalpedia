-- Prove2me | Theorems.hex_fb.hex_ab.Thm_BOLDSelect_Balance_bold_normal_allocation_rate
-- name    : BOLDSelect.Balance.bold_normal_allocation_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:57:44.586749+00:00
-- url     : https://prove2.me/theorems/fbab6ea7-6910-55d9-9ac6-fd48e5d36bc7
-- title:
--   Normal BOLD: $|N^n_x/n-\alpha_x|=O(\sqrt{\log\log n/n})$ a.s. (allocation rate)
-- statement:
--   BOLD learns the optimal static allocation at the rate of the law of the iterated logarithm, in the case of normal sampling distributions.
--
--   Let $F_x=\mathcal N(\theta,\lambda_x^2)$ with known variances $\lambda_x^2>0$, and let $M>2$. The true means $\mu_x$ are distinct, with unique best alternative $x^*$. Let $x^0,x^1,\dots$ be a run of BOLD on independent observations $W_{x,k}\sim\mathcal N(\mu_x,\lambda_x^2)$, from an arbitrary initial vector $\theta^0$.
--
--   Then there is an allocation $\alpha$ with the following properties:
--
--   1. $\alpha_x>0$ for all $x$ and $\sum_x\alpha_x=1$;
--   2. $\alpha$ satisfies the total balance condition (7), $\alpha_{x^*}^2/\lambda_{x^*}^2=\sum_{x\neq x^*}\alpha_x^2/\lambda_x^2$;
--   3. $\alpha$ satisfies the individual balance conditions (8): $(\mu_x-\mu_{x^*})^2/(\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x)$ does not depend on $x\neq x^*$;
--   4. almost surely there is a constant $C$ such that for all large $n$ and all $x$,
--   $$
--   \left|\frac{N^n_x}{n}-\alpha_x\right|\le C\sqrt{\frac{\log\log n}{n}} .
--   $$
--
--   Conditions 1–3 identify $\alpha$ as the large-deviations optimal allocation of problem (2). The paper shows that BOLD's sample proportions converge to this allocation; this theorem gives the speed of that convergence, the same $\sqrt{\log\log n/n}$ speed at which the sample means converge.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, optimality conditions (7)-(8), p. 3371; Theorems 3-4 and the discussion that BOLD learns the optimal allocation, pp. 3373-3375; normal case of Chen and Ryzhov (2019b), cited p. 3375.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_normal_allocation_rate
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
      ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : Fin M,
        |(sampleCount (fun m => X m ω) n x : ℝ) / n - α x| ≤
          C * Real.sqrt (Real.log (Real.log n) / n) := by sorry

end BOLDSelect.Balance
