-- Prove2me | Theorems.hex_f8.hex_31.Thm_BOLDSelect_Balance_bold_no_degenerate_limit_of_regular
-- name    : BOLDSelect.Balance.bold_no_degenerate_limit_of_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:26:45.802325+00:00
-- url     : https://prove2.me/theorems/f831bdca-cb91-5060-97c4-9c42e2dc0c12
-- title:
--   Theorem 1, degenerate case, under local non-degeneracy of $D_x$
-- statement:
--   This is the degenerate case of Theorem 1 (consistency of BOLD), proved under an additional local non-degeneracy hypothesis on the derivatives $D_x(u;\theta)=\partial_uI_x(u;\theta)$.
--
--   Fix one sample path. Assume:
--
--   1. the observations satisfy the strong law $\frac1k\sum_{j<k}W^j_x\to\mu_x$ and lie in the parameter spaces $\Theta_x$, the true means $\mu_x$ are distinct and interior to $H_x=[a_x,b_x]$, and Assumptions 1–3 hold;
--   2. $x^0,x^1,\dots$ is a run of BOLD (Figure 1);
--   3. (**local non-degeneracy**) for every alternative $x$ and every $q\in\Theta_x$ there are $\rho,\kappa>0$ and $L$ such that
--   $$
--   \kappa\,|v-\theta|\;\le\;|D_x(v;\theta)|\;\le\;L\,|v-\theta|\qquad\text{whenever }|\theta-q|<\rho,\ |v-q|<\rho .
--   $$
--
--   Then the run cannot end in the following configuration: one alternative $s$ is sampled infinitely often ($N^n_s\to\infty$), every other alternative is sampled only finitely often, and some $z\ne s$ has frozen sample mean $\theta^n_z=\mu_s$ for all large $n$.
--
--   This is the configuration that the paper's argument for Theorem 1 does not cover; it remains open under Assumptions 1–3 alone (`bold_no_degenerate_limit`). Condition 3 says that each rate function is uniformly locally quadratic near the diagonal. It holds for normal, Bernoulli, and other regular exponential families, where $D_x(v;\theta)$ is the difference of the natural parameters at $v$ and $\theta$. Under it, the conclusion holds even without the restriction on $z$: an alternative sampled infinitely often cannot be the only one.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorem 1 and the sketch of its proof, pp. 3373-3374; Assumptions 1-3, p. 3373-3374. The local non-degeneracy hypothesis is an added assumption (not in the source).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_no_degenerate_limit_of_regular
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hReg : ∀ x, ∀ q ∈ Θ x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs) :
    ¬ ∃ s : Fin M, Tendsto (fun n => sampleCount xs n s) atTop atTop ∧
        (∀ x, x ≠ s → ∃ K : ℕ, ∀ᶠ n in atTop, sampleCount xs n x = K) ∧
        ∃ z, z ≠ s ∧ ∀ᶠ n in atTop, sampleMean θ0 w xs n z = μ s := by sorry

end BOLDSelect.Balance
