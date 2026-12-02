-- Prove2me | Theorems.hex_ea.hex_9e.Thm_BOLDSelect_Balance_bold_learns_unique_optimal_allocation_of_regular_strict
-- name    : BOLDSelect.Balance.bold_learns_unique_optimal_allocation_of_regular_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:09:44.524538+00:00
-- url     : https://prove2.me/theorems/ea9ea242-eec0-59b8-bfee-61ed5a25a8fc
-- title:
--   BOLD learns the unique optimal static allocation (general families, corrected hypotheses)
-- statement:
--   BOLD learns the optimal static allocation, which is unique: under the corrected hypotheses of the main theorem, problem (2) has exactly one positive optimal allocation $\alpha$, and BOLD's sampling proportions converge to it almost surely.
--
--   Let $M>2$ alternatives have sampling distributions $F_x=\mathrm{Fam}_x(\mu_x)$ with distinct means and a unique best alternative $x^*$. Suppose the standing parameter-space convention and Assumptions 1–3 of the source hold. Suppose also:
--
--   1. local non-degeneracy: $\kappa|v-\theta|\le|D_x(v;\theta)|\le L|v-\theta|$ near the diagonal;
--   2. strict monotonicity of $u\mapsto D_x(u;\theta)$ on the effective domain.
--
--   Run BOLD (Figure 1) on independent samples, and let $N^n_x$ be the number of samples of $x$ among the first $n$. Write $\Gamma_x(\gamma)$ for the pairwise rate (4) of an allocation $\gamma$. Then there is an allocation $\alpha$ such that:
--
--   1. $\alpha_x>0$ for every $x$ and $\sum_x\alpha_x=1$;
--   2. $\alpha$ is optimal for (2): for every allocation $\beta\ge0$ with $\sum_x\beta_x=1$ and every $x\ne x^*$ there is $y\ne x^*$ with $\Gamma_y(\beta)\le\Gamma_x(\alpha)$;
--   3. every positive optimal allocation $\alpha'$ of total mass $1$ equals $\alpha$;
--   4. almost surely,
--   $$\lim_{n\to\infty}\frac{N^n_x}{n}=\alpha_x\qquad\text{for every }x .$$
--
--   This is the source's main message, that "BOLD learns the solution to (5)–(6), with probability 1" (p. 3372) and that the optimal static allocation "can provably be learned" (p. 3373). It is stated for general families, and the learned allocation is identified as the unique solution of the static problem.
--
--   **Formalization Note** Hypotheses as in `bold_learns_optimality_conditions_of_regular_strict` (`hReg`, `hS`; no Assumption 4). Rates are the $[0,\infty]$-valued `rateE`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), conditions (5)-(6), pp. 3370-3371; §4, 'BOLD learns the solution to (5)-(6), with probability 1', pp. 3372-3373; Theorems 1-4 and their proof outlines, pp. 3373-3375; 'can provably be learned', p. 3373.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_unique_optimal_allocation_of_regular_strict
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hReg : ∀ x, ∀ q ∈ Θ x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
      (∀ α' : Fin M → ℝ, (∀ x, 0 < α' x) → ∑ x, α' x = 1 →
        (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
          (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
          (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α' xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (α' x) * rateE Fam x v (μ x))) → α' = α) ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by sorry

end BOLDSelect.Balance
