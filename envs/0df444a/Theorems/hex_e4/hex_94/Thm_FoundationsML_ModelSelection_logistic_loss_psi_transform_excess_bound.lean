-- Prove2me | Theorems.hex_e4.hex_94.Thm_FoundationsML_ModelSelection_logistic_loss_psi_transform_excess_bound
-- name    : FoundationsML.ModelSelection.logistic_loss_psi_transform_excess_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:02:44.523874+00:00
-- url     : https://prove2.me/theorems/e494b788-4748-4cc2-8591-6c4920d51422
-- title:
--   Logistic loss: $1-H_2\big(\frac{1+(R(h)-R^*)}{2}\big)\le\mathcal L_\Phi(h)-\mathcal L^*_\Phi$
-- statement:
--   The $\psi$-transform comparison inequality for the logistic loss, which sharpens Theorem 4.7.
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$, $\eta:\mathcal X\to[0,1]$ a measurable conditional probability, and $h$ a measurable scoring function with integrable logistic loss $\Phi(u)=\log_2(1+e^u)$. Let $R(h)$ be the classification error of $\operatorname{sgn}h$ and $R^*$ the Bayes error. Write
--   $$H_2(p)=-p\log_2p-(1-p)\log_2(1-p)$$
--   for the binary entropy in bits, so that $\mathcal L_\Phi^*=\mathbb E_x[H_2(\eta(x))]$ is the minimal logistic risk. Then, with $\theta=R(h)-R^*$,
--   $$\psi(\theta):=\frac{(1+\theta)\ln(1+\theta)+(1-\theta)\ln(1-\theta)}{2\ln2}=1-H_2\Big(\frac{1+\theta}{2}\Big)\ \le\ \mathcal L_\Phi(h)-\mathcal L_\Phi^* .$$
--
--   $\psi(\theta)$ is the Kullback–Leibler divergence, in bits, between Bernoulli($\frac{1+\theta}{2}$) and a fair coin. Pinsker's inequality gives $\psi(\theta)\ge\theta^2/(2\ln2)$. So this theorem implies $R(h)-R^*\le\sqrt{2\ln2}\,(\mathcal L_\Phi(h)-\mathcal L_\Phi^*)^{1/2}$, which is already sharper than the bound Theorem 4.7 gives with the book's constants ($\sqrt2$ instead of $\sqrt{2\ln2}$). Because $\psi$ is the convex $\psi$-transform of the logistic loss (Bartlett, Jordan and McAuliffe 2006), no better comparison of this form holds.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and logistic loss (p. 77); psi-transform: Bartlett, Jordan, McAuliffe, Convexity, classification, and risk bounds, JASA 2006, Theorem 1

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Sharpest comparison inequality for the logistic loss (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Theorem 4.7 and p. 77; ψ-transform of Bartlett,
Jordan & McAuliffe 2006): with `θ = R(h) − R*` and `Δ = L_log(h) − ∫ H₂(η)`,
`((1+θ) log(1+θ) + (1−θ) log(1−θ)) / (2 log 2) ≤ Δ`, i.e. `1 − H₂((1+θ)/2) ≤ Δ`. -/
theorem logistic_loss_psi_transform_excess_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x)) DX) :
    ((1 + (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η))) *
        Real.log (1 + (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η))) +
      (1 - (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η))) *
        Real.log (1 - (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)))) / (2 * Real.log 2) ≤
      ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) h -
        ∫ x, (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) ∂DX := by sorry

end FoundationsML.ModelSelection
