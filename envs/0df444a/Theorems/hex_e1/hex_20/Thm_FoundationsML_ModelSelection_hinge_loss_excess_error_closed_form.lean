-- Prove2me | Theorems.hex_e1.hex_20.Thm_FoundationsML_ModelSelection_hinge_loss_excess_error_closed_form
-- name    : FoundationsML.ModelSelection.hinge_loss_excess_error_closed_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:54:16.357823+00:00
-- url     : https://prove2.me/theorems/e1201a7e-d5e1-5a89-ac1b-a6329e33f876
-- title:
--   Hinge loss: $R(h)-R^*\le\mathcal L_{\rm hinge}(h)-\mathbb E[2\min(\eta,1-\eta)]$
-- statement:
--   Excess-error bound for the hinge loss, with the optimal hinge loss in closed form (Section 4.7).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and let $\eta:\mathcal X\to[0,1]$ be measurable, with $\eta(x)=\mathbb P[y=+1\mid x]$. For the hinge loss $\Phi(u)=\max(0,1+u)$, the expected $\Phi$-loss of a scoring function $h$ is
--   $$\mathcal L_{\rm hinge}(h)=\mathbb E_{x\sim D_{\mathcal X}}\big[\eta(x)\max(0,1-h(x))+(1-\eta(x))\max(0,1+h(x))\big].$$
--   Then for every measurable $h:\mathcal X\to\mathbb R$ with integrable hinge loss,
--   $$R(h)-R^*\ \le\ \mathcal L_{\rm hinge}(h)-\mathbb E_{x\sim D_{\mathcal X}}\big[2\min(\eta(x),1-\eta(x))\big].$$
--
--   The book states that the hinge loss satisfies the assumption of Theorem 4.7 with $s=1$ and $c=\frac12$, giving $R(h)-R^*\le\mathcal L_\Phi(h)-\mathcal L^*_\Phi$. Here the optimal hinge loss is explicit. The $\Phi$-Bayes solution $h^*_\Phi(x)=\operatorname{sign}(\eta(x)-\frac12)\in\{\pm1\}$ is measurable, and $\mathcal L^*_\Phi=\mathbb E[2\min(\eta,1-\eta)]$, which is twice the Bayes error $R^*$ (see `hinge_phi_loss_pointwise_min`).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 and the hinge-loss example (p. 77)

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.7 for the hinge loss with the optimal Φ-loss in closed form (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.7, p. 77): for measurable
`η` with values in `[0,1]` and any measurable `h` with integrable hinge loss,
`R(h) − R* ≤ L_hinge(h) − E[2 min(η, 1 − η)]`, since `L*_hinge = E[2 min(η, 1 − η)]`. -/
theorem hinge_loss_excess_error_closed_form {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => max 0 (1 + t)) x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      ExpectedPhiLoss DX η (fun t => max 0 (1 + t)) h - ∫ x, 2 * min (η x) (1 - η x) ∂DX := by sorry

end FoundationsML.ModelSelection
