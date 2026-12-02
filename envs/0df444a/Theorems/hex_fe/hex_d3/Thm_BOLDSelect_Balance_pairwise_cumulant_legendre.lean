-- Prove2me | Theorems.hex_fe.hex_d3.Thm_BOLDSelect_Balance_pairwise_cumulant_legendre
-- name    : BOLDSelect.Balance.pairwise_cumulant_legendre
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:13:39.479987+00:00
-- url     : https://prove2.me/theorems/fed3cbe7-06be-5bee-8f11-2e33539e47dd
-- title:
--   Legendre transform of $\alpha_1\Psi_x(\gamma_1/\alpha_1)+\alpha_2\Psi_y(\gamma_2/\alpha_2)$ is $\alpha_1I_x+\alpha_2I_y$
-- statement:
--   **Legendre transform of the limiting pairwise cumulant (the Gärtner–Ellis step behind (4)).**
--
--   Let $F_x(\theta)$ and $F_y(\vartheta)$ be probability distributions on $\mathbb R$ with log-moment generating functions
--   $$\Psi_x(\gamma)=\log\mathbb E\,e^{\gamma W_x}\in(-\infty,\infty],\qquad \Psi_y(\gamma)=\log\mathbb E\,e^{\gamma W_y},$$
--   and Fenchel–Legendre transforms
--   $$I_x(u;\theta)=\sup_\gamma\big(\gamma u-\Psi_x(\gamma)\big),\qquad I_y(u;\vartheta)=\sup_\gamma\big(\gamma u-\Psi_y(\gamma)\big).$$
--   Let $\alpha_1,\alpha_2>0$ be allocation proportions. Define
--   $$\Lambda(\gamma_1,\gamma_2)=\alpha_1\Psi_x(\gamma_1/\alpha_1)+\alpha_2\Psi_y(\gamma_2/\alpha_2).$$
--   This is the limiting scaled cumulant $\lim_n\frac1n\log\mathbb E\,e^{n(\gamma_1\theta^n_x+\gamma_2\theta^n_y)}$ of two independent sample means based on $\alpha_1n$ and $\alpha_2n$ samples. Then for all $u_1,u_2\in\mathbb R$,
--   $$\sup_{(\gamma_1,\gamma_2)\in\mathbb R^2}\Big(\gamma_1u_1+\gamma_2u_2-\Lambda(\gamma_1,\gamma_2)\Big)=\alpha_1I_x(u_1;\theta)+\alpha_2I_y(u_2;\vartheta),$$
--   as an identity in $[-\infty,\infty]$.
--
--   In the paper (p. 3370) the Gärtner–Ellis theorem is applied to the pair $(\theta^n_{x^*},\theta^n_x)$. The rate function of the pair is the Legendre transform of $\Lambda$, which this theorem identifies as $\alpha_{x^*}I_{x^*}(u_1;\mu_{x^*})+\alpha_xI_x(u_2;\mu_x)$. Minimizing over the closed set $\{u_1\le u_2\}$, the event that $x$ beats $x^*$, then gives the pairwise rate (4),
--   $$\inf_{u}\ \alpha_{x^*}I_{x^*}(u;\mu_{x^*})+\alpha_xI_x(u;\mu_x).$$
--
--   **Formalization Note.** $\Psi$ is the platform's `logMGF` and $I$ is `rateI`. Both are `EReal`-valued, and $\Psi$ may equal $+\infty$, so no moment assumption is needed. The proof uses only that $\Psi>-\infty$, which holds for probability measures.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: definition of Ψ_x and I_x(u; μ_x) = sup_γ γu − Ψ_x(γ), the cumulant splitting and the Gärtner–Ellis derivation of eq. (4).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pairwise_cumulant_legendre {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x y : Fin M) (θx θy : ℝ)
    (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) (u₁ u₂ : ℝ) :
    ⨆ γ : ℝ × ℝ, ((γ.1 * u₁ + γ.2 * u₂ : ℝ) : EReal) -
        ((α₁ : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (Fam x θx) id (γ.1 / α₁) +
          (α₂ : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (Fam y θy) id (γ.2 / α₂)) =
      (α₁ : EReal) * rateI Fam x u₁ θx + (α₂ : EReal) * rateI Fam y u₂ θy := by sorry

end BOLDSelect.Balance
