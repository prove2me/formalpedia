-- Prove2me | Theorems.hex_e4.hex_f5.Thm_FoundationsML_ModelSelection_convex_surrogate_psi_massart_linear_bound
-- name    : FoundationsML.ModelSelection.convex_surrogate_psi_massart_linear_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:06:38.115417+00:00
-- url     : https://prove2.me/theorems/e4f54531-973f-52d8-92c8-e140f26f1394
-- title:
--   $\psi$-transform under Massart noise: $R(h)-R^*\le\frac{\gamma}{\psi(\gamma)}(\mathcal L_\Phi(h)-\mathcal L^*_\Phi)$
-- statement:
--   Under Massart's noise condition, any $\psi$-transform comparison of the form in Theorem 4.7 turns into a linear bound of the excess error by the excess surrogate risk.
--
--   Assume the setting of Theorem 4.7:
--
--   - $D_{\mathcal X}$ is a probability distribution and $\eta:\mathcal X\to[0,1]$ is measurable;
--   - $\Phi$ is convex and non-decreasing;
--   - $h^*_\Phi$ is a measurable pointwise minimizer of $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$ with integrable loss.
--
--   Let $\psi$ be convex on $[0,1]$ with $\psi(0)\le0$ and
--   $$\psi\big(|2\eta(x)-1|\big)\le\Phi(0)-L_\Phi\big(x,h^*_\Phi(x)\big)\qquad\text{for all }x .$$
--   Assume **Massart's noise condition** $|2\eta(x)-1|\ge\gamma$ for all $x$, with $0<\gamma\le1$ and $\psi(\gamma)>0$. Then for every measurable $h$ with integrable $\Phi$-loss,
--   $$R(h)-R^*\le\frac{\gamma}{\psi(\gamma)}\Big(\mathcal L_\Phi(h)-\mathcal L_\Phi(h^*_\Phi)\Big).$$
--
--   With $\psi(\theta)=(\theta/(2c))^s$ from Zhang's condition, this recovers `convex_surrogate_bound_massart_noise`, with constant $\gamma/\psi(\gamma)=2c^s(\gamma/2)^{1-s}$. With the $\psi$-transforms of the exponential and logistic losses, it gives the corresponding linear bounds, e.g. $\gamma/(1-\sqrt{1-\gamma^2})$ for the exponential loss.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76); P. L. Bartlett, M. I. Jordan, J. D. McAuliffe, Convexity, classification, and risk bounds, JASA 101 (2006), Section 2.3 (low noise)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- ψ-transform form of Theorem 4.7 under Massart noise (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Theorem 4.7, p. 76; Bartlett, Jordan & McAuliffe
2006, Section 2.3): if `ψ` is convex on `[0,1]` with `ψ(0) ≤ 0`,
`ψ(|2η − 1|) ≤ Φ(0) − L_Φ(x, h*_Φ(x))`, and `|2η − 1| ≥ γ` with `ψ(γ) > 0`, then
`R(h) − R* ≤ (γ / ψ(γ)) (L_Φ(h) − L_Φ(h*_Φ))`. -/
theorem convex_surrogate_psi_massart_linear_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (hΦmono : Monotone Φ)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX)
    (ψ : ℝ → ℝ) (hψconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ) (hψ0 : ψ 0 ≤ 0)
    (hψbound : ∀ x, ψ |2 * η x - 1| ≤ Φ 0 - PhiLossPointwise η Φ x (hΦstar x))
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hψγ : 0 < ψ γ)
    (hmassart : ∀ x, γ ≤ |2 * η x - 1|)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      γ / ψ γ * (ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar) := by sorry

end FoundationsML.ModelSelection
