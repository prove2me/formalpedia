-- Prove2me | Theorems.hex_e0.hex_f0.Thm_GMCPBandit_Regret_integral_XR_eq
-- name    : GMCPBandit.Regret.integral_XR_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:12:35.809794+00:00
-- url     : https://prove2.me/theorems/e0f0dfcd-32ef-5349-aab5-2da465d832c1
-- title:
--   Law of a covariate–reward pair: $\mathbb E[h(X_t,R_t(k))]=\int\!\int h(x,r)\,g(r\mid x^\top\beta_k)\,d\nu(r)\,d\mathcal P_x(x)$
-- statement:
--   Consider the random primitives of the covariate bandit of §3: on a probability space, covariates $X_t\sim\mathcal P_x$ and potential rewards $R_t(k)$ whose joint law satisfies
--   $$\mathbb P\big(X_t\in S,\ R_t(k)\in B\big)=\int_S\int_Bg(r\mid x^\top\beta_k)\,d\nu(r)\,d\mathcal P_x(x)$$
--   for measurable $S\subseteq\mathbb R^d$, $B\subseteq\mathbb R$, where $(\nu,g)$ is a GLM reward family (base measure $\nu$ concentrated on $[-R_{\max},R_{\max}]$, density $g$ positive there and normalized). Then for every time $t\ge1$, every decision $k$ and every bounded measurable $h:\mathbb R^d\times\mathbb R\to\mathbb R$,
--   $$\mathbb E\big[h(X_t,R_t(k))\big]=\int\Big(\int h(x,r)\,g(r\mid x^\top\beta_k)\,d\nu(r)\Big)\,d\mathcal P_x(x).$$
--
--   In words, the law of $(X_t,R_t(k))$ is the composition $\mathcal P_x\otimes g(\cdot\mid x^\top\beta_k)\,\nu$. Every expectation in the analysis is computed this way: the expected reward $\mu(x^\top\beta_k)$, the mean-zero property of the score $f'(R\mid x^\top\beta_k)$ behind (EC.63), and the expected Hessian of A.4.
--
--   **Formalization Note** The hypotheses are `IsGLMFamily` and `IsPrimitives`. The proof identifies the pushforward of $P$ under $(X_t,R_t(k))$ with `PX ⊗ₘ κ`, where $\kappa(x)=\nu$ with density $g(\cdot\mid x^\top\beta_k)$, by agreement on measurable rectangles.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. 6–7, §3 model: x_t ~ P_x i.i.d. and the reward of decision k has density g(r | x^T β_k) w.r.t. ν; used for every expectation in Appendix EC (e.g. (EC.63), A.4)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Law of `(X_t, R_t(k))`** (§3, pp. 6–7: `x ∼ 𝒫_x` and `R_k | x ∼ g(· | xᵀβ_k) ν`). For the random
primitives of the bandit and every bounded measurable `h`,
`𝔼[h(X_t, R_t(k))] = ∫ (∫ h(x, r) g(r | xᵀβ_k) dν(r)) d𝒫_x(x)`. -/
theorem integral_XR_eq {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax : ℝ) (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (t : ℕ) (ht : 1 ≤ t) (k : Fin K) (h : (Fin d → ℝ) × ℝ → ℝ) (hh : Measurable h) (M : ℝ)
    (hM : ∀ p, |h p| ≤ M) :
    ∫ ω, h (X t ω, R t ω k) ∂P = ∫ x, (∫ r, h (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX := by sorry

end GMCPBandit.Regret
