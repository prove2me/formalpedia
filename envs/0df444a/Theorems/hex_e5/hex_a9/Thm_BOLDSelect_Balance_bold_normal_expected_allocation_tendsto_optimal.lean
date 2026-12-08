-- Prove2me | Theorems.hex_e5.hex_a9.Thm_BOLDSelect_Balance_bold_normal_expected_allocation_tendsto_optimal
-- name    : BOLDSelect.Balance.bold_normal_expected_allocation_tendsto_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:01:51.783587+00:00
-- url     : https://prove2.me/theorems/e5a95624-bc9d-527c-aacc-862b0b5a79f0
-- title:
--   Normal BOLD: expected sampling proportions converge to the optimal allocation
-- statement:
--   For normal outputs, the expected fraction of the budget that BOLD allocates to each alternative converges to the optimal allocation.
--
--   Let there be $M>2$ alternatives with normal outputs $\mathcal N(\mu_x,\lambda_x^2)$, known variances $\lambda_x^2>0$, distinct means and unique best alternative $x^*$. Let $\{W^k_x\}$ be independent observations with these laws. Let $x^0,x^1,\dots$ be any measurable run of BOLD (Figure 1) from arbitrary initial means $\theta^0$, and write $N^n_x$ for the sample counts. Then there is an allocation $\alpha$ with $\alpha_x>0$ and $\sum_x\alpha_x=1$ satisfying the optimality conditions (7)–(8) of the normal case,
--
--   $$
--   \frac{\alpha_{x^*}^2}{\lambda_{x^*}^2}=\sum_{x\ne x^*}\frac{\alpha_x^2}{\lambda_x^2},\qquad
--   \frac{(\mu_x-\mu_{x^*})^2}{\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x}=\frac{(\mu_y-\mu_{x^*})^2}{\lambda_{x^*}^2/\alpha_{x^*}+\lambda_y^2/\alpha_y}\quad(x,y\ne x^*),
--   $$
--
--   such that for every alternative $x$
--
--   $$
--   \lim_{n\to\infty}\mathbb E\Big[\frac{N^n_x}{n}\Big]=\alpha_x .
--   $$
--
--   The paper shows that BOLD learns the solution of the optimality conditions with probability 1 (Section 4, p. 3373). For normal outputs these are (7)–(8) (p. 3371). This statement is the corresponding claim in expectation: on average, BOLD spends asymptotically the optimal share of the budget on each alternative.
--
--   **Formalization Note** The family is `gaussianReal θ (s x)` with $s_x=\lambda_x^2\neq0$. The decisions `X n` are assumed measurable.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, normal-case optimality conditions (7)-(8), p. 3371; BOLD Figure 1, p. 3372; Section 4: 'BOLD learns the solution to (5)-(6), with probability 1', p. 3373; normal family

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_normal_expected_allocation_tendsto_optimal
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ) ∧
      (∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
        (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y)) ∧
      ∀ x : Fin M,
        Tendsto (fun n => ∫ ω, (sampleCount (fun m => X m ω) n x : ℝ) / n ∂P) atTop
          (𝓝 (α x)) := by sorry

end BOLDSelect.Balance
