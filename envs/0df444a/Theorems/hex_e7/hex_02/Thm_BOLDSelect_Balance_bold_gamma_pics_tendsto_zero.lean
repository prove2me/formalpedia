-- Prove2me | Theorems.hex_e7.hex_02.Thm_BOLDSelect_Balance_bold_gamma_pics_tendsto_zero
-- name    : BOLDSelect.Balance.bold_gamma_pics_tendsto_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:55:21.612862+00:00
-- url     : https://prove2.me/theorems/e702d911-35d4-582e-98cf-73835a73d196
-- title:
--   Gamma BOLD: the probability of incorrect selection tends to $0$
-- statement:
--   For gamma outputs with known shapes, the probability that BOLD selects a wrong alternative tends to zero.
--
--   Let there be $M>2$ alternatives whose outputs are gamma distributed with known shape $k_x>0$ and unknown mean $\mu_x>0$, i.e. $\mathrm{Gamma}(k_x,\ \text{rate } k_x/\mu_x)$, with distinct means. Let $x^*$ be the unique best alternative. Let $\{W^k_x\}$ be independent observations with these laws. Let $x^0,x^1,\dots$ be any measurable run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$, and write $\theta^n_x$ for the sample means. Then
--
--   $$
--   \lim_{n\to\infty}\mathbb P\big(x^*\notin\arg\max_x\theta^n_x\big)=0 .
--   $$
--
--   For gamma families (which include the exponential family, $k_x=1$), BOLD is consistent (Theorem 1, p. 3374), so the probability of incorrect selection $\mathbb P(x^{*,n}\ne x^*)$ (p. 3369) vanishes. This contrasts with the discrete Poisson family, where it stays bounded away from zero.
--
--   **Formalization Note** The family is `gammaMeasure (k x) (k x / θ)` for $\theta>0$, with a Dirac mass at $\theta\le0$. The allocation decisions `X n` are assumed measurable, and `IsBOLD` allows arbitrary tie-breaking.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: probability of incorrect selection P(x^{*,n} != x^*), p. 3369; BOLD Figure 1, p. 3372; Section 4: Theorem 1 (consistency), p. 3374; gamma family with known shape

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_gamma_pics_tendsto_zero
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    Tendsto (fun n => P {ω | xstar ∉
      argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)}) atTop (𝓝 0) := by sorry

end BOLDSelect.Balance
