-- Prove2me | Theorems.hex_f5.hex_65.Thm_BOLDSelect_Balance_cramer_sampleMean_lower_bound
-- name    : BOLDSelect.Balance.cramer_sampleMean_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:02:49.427412+00:00
-- url     : https://prove2.me/theorems/f565b383-afde-587d-8017-62465879d33d
-- title:
--   Cramér lower bound: $P(|\bar y_m-\Psi'(l)|<\delta)\ge e^{-m(l\Psi'(l)+|l|\delta-\Psi(l))}(1-\Psi''(l)/(m\delta^2))$
-- statement:
--   **Finite-sample Cramér lower bound for the sample mean (the lower-bound half of the Gärtner–Ellis argument).**
--
--   Let $F$ be a probability distribution on $\mathbb R$ with cumulant generating function $\Psi(\lambda)=\log\int e^{\lambda w}\,F(dw)$, and let $l$ be an interior point of the set of $\lambda$ where $\int e^{\lambda w}F(dw)<\infty$. Let $v=\Psi'(l)$. For $m\ge1$ i.i.d. samples $y_1,\dots,y_m\sim F$ and every $\delta>0$,
--   $$F^{\otimes m}\Big(\Big|\frac1m\sum_{i=1}^m y_i-v\Big|<\delta\Big)\ \ge\ \exp\!\Big(-m\big(l\,v+|l|\,\delta-\Psi(l)\big)\Big)\Big(1-\frac{\Psi''(l)}{m\,\delta^2}\Big)_+ .$$
--
--   Since $l\,v-\Psi(l)=\Psi^*(v)$ is the Legendre transform of $\Psi$ at $v=\Psi'(l)$, taking $\frac1m\log$, letting $m\to\infty$ and then $\delta\to0$ gives
--   $$\liminf_{m\to\infty}\frac1m\log P\big(|\theta_m-v|<\delta\big)\ge-\Psi^*(v)-|l|\delta .$$
--   This is the lower bound in the Gärtner–Ellis (Cramér) theorem that the paper uses on p. 3370 to identify the pairwise rate (3) with the Legendre-transform form (4). It matches the Chernoff upper bound already on the platform (`sampleMean_cramer_upper`, `pairwise_chernoff_bound`) at every value $v$ attained as a tilted mean.
--
--   **Formalization Note.** $\Psi$ is Mathlib's `cgf id F`, $\Psi'(l)$ is `deriv (cgf id F) l` and $\Psi''(l)$ is `iteratedDeriv 2 (cgf id F) l`. Probabilities are in `ℝ≥0∞`, where truncated subtraction makes $1-x$ equal to $(1-x)_+$ automatically.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the Gärtner–Ellis theorem applied to derive eq. (4) (lower-bound half: finite-sample Cramér lower bound by tilting; Dembo and Zeitouni 2009, Section 2.2.1, proof of Cramér's theorem, lower bound)

import Theorems.hex_ad.hex_c5.Thm_BOLDSelect_Balance_iid_tilt_change_of_measure
import Theorems.hex_19.hex_7a.Thm_BOLDSelect_Balance_tilted_sampleMean_concentration

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem cramer_sampleMean_lower_bound (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : l ∈ interior (integrableExpSet id F)) (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    ENNReal.ofReal (Real.exp (-(m * (l * deriv (cgf id F) l + |l| * δ - cgf id F l)))) *
        (1 - ENNReal.ofReal (iteratedDeriv 2 (cgf id F) l / (m * δ ^ 2))) ≤
      (Measure.pi fun _ : Fin m => F) {y | |(∑ i, y i) / m - deriv (cgf id F) l| < δ} := by sorry

end BOLDSelect.Balance
