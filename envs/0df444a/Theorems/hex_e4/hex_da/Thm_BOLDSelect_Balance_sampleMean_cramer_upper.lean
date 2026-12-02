-- Prove2me | Theorems.hex_e4.hex_da.Thm_BOLDSelect_Balance_sampleMean_cramer_upper
-- name    : BOLDSelect.Balance.sampleMean_cramer_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:24:21.832743+00:00
-- url     : https://prove2.me/theorems/e4da7d2b-3a44-593a-939e-e2d9c1aed365
-- title:
--   Cramér upper bound: $\log P(\theta_x\le u)\le -m\,I_x(u;\mu_x)$ for $u\le\mu_x$
-- statement:
--   **Cramér upper bound for one sample mean: $I_x(\cdot;\mu_x)$ controls the tails of $\theta_x$.**
--
--   Let $(W_{z,k})$ be the observation array: mutually independent, with $W_{x,k}\sim F_x(\mu_x)$, a probability law with finite mean $\mu_x$. Let
--   $$I_x(u;\mu_x)=\sup_\gamma\big(\gamma u-\log\mathbb E\,e^{\gamma W_x}\big)\in[0,\infty]$$
--   be its Fenchel–Legendre rate function. For $m\ge1$ let $\theta_x=\frac1m\sum_{k<m}W_{x,k}$ be the sample mean of $m$ samples. Then for every real $u$:
--
--   1. If $u\le\mu_x$, then $\log P(\theta_x\le u)\le-m\,I_x(u;\mu_x)$.
--   2. If $u\ge\mu_x$, then $\log P(\theta_x\ge u)\le-m\,I_x(u;\mu_x)$.
--
--   Equivalently, $P(\theta_x\le u)\le e^{-mI_x(u;\mu_x)}$ below the mean and $P(\theta_x\ge u)\le e^{-mI_x(u;\mu_x)}$ above it, for every finite $m$.
--
--   This is the non-asymptotic half of Cramér's theorem. It explains the role of $I_x(u;\mu_x)$ in Section 2 of the paper (p. 3370): it is the exponential rate at which the sample mean of alternative $x$ deviates to the level $u$. With $m=\alpha_xn$ samples the rate becomes $\alpha_xI_x(u;\mu_x)$, which is the form in which $I_x$ enters the pairwise rate (4).
--
--   **Formalization Note.** `rateI Fam x u (μ x)` is $I_x(u;\mu_x)$ as an extended real, and logarithms of probabilities are extended reals ($\log0=-\infty$). The bounds therefore hold without any moment-generating-function assumption: when $I_x(u;\mu_x)=+\infty$ they assert that the probability is zero.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: Ψ_x(γ) = log E(e^{γ W_x}) and the Fenchel–Legendre transform I_x(u; μ_x) = sup_γ γu − Ψ_x(γ), the individual rate function governing the deviations of the sample mean θ^n_x that enter eq. (4)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem sampleMean_cramer_upper {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W) (x : Fin M)
    (hP : IsProbabilityMeasure (Fam x (μ x))) (hint : Integrable id (Fam x (μ x)))
    (hmean : ∫ t, t ∂(Fam x (μ x)) = μ x) (m : ℕ) (hm : 0 < m) (u : ℝ) :
    (u ≤ μ x → ENNReal.log (P {ω | (∑ k ∈ Finset.range m, W x k ω) / m ≤ u}) ≤
        -((m : EReal) * rateI Fam x u (μ x))) ∧
      (μ x ≤ u → ENNReal.log (P {ω | u ≤ (∑ k ∈ Finset.range m, W x k ω) / m}) ≤
        -((m : EReal) * rateI Fam x u (μ x))) := by sorry

end BOLDSelect.Balance
