-- Prove2me | Theorems.hex_e2.hex_29.Thm_PriorAgnosticAgg_integral_integral_le_of_two_point
-- name    : PriorAgnosticAgg.integral_integral_le_of_two_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:39:23.775015+00:00
-- url     : https://prove2.me/theorems/e2298c88-dc82-5045-ab8e-80a091d752bf
-- title:
--   Bilinear two-point reduction over pairs of mean-$\lambda$ laws
-- statement:
--   Let $K:[0,1]^2\to\mathbb R$ be jointly measurable and bounded, $|K|\le M$ on $[0,1]^2$. Let $P_1,P_2$ be probability measures on $[0,1]$, both with mean $\lambda\in(0,1)$. Suppose that for all pairs of two-point mean-$\lambda$ laws the double average is at most $c$: whenever $\alpha_i,a_i,b_i\in[0,1]$ and $\alpha_i a_i+(1-\alpha_i)b_i=\lambda$ for $i=1,2$,
--   $$\alpha_1\big(\alpha_2K(a_1,a_2)+(1-\alpha_2)K(a_1,b_2)\big)+(1-\alpha_1)\big(\alpha_2K(b_1,a_2)+(1-\alpha_2)K(b_1,b_2)\big)\le c .$$
--   Then
--   $$\int\!\!\int K(p,q)\,P_2(dq)\,P_1(dp)\le c .$$
--
--   This is the bilinear version used in the proof of Eqn. (6): the normalized regret $B_{\lambda_2}(f^\dagger\mid P_1,P_2)=\iint\Phi_{\lambda_2}\,dP_1\,dP_2$ is affine in each marginal, so its supremum over $K(\lambda_2)\times K(\lambda_2)$ equals its supremum over $K_2(\lambda_2)\times K_2(\lambda_2)$.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3 / Eqn. (6), pp. 10-11: 'every extreme point of the set K(lambda_2) must be supported on at most two points', hence sup over K(lambda_2) = sup over K_2(lambda_2)

import Mathlib

open MeasureTheory Set

namespace PriorAgnosticAgg
theorem integral_integral_le_of_two_point (K : ℝ → ℝ → ℝ) (hK : Measurable (Function.uncurry K))
    (M : ℝ) (hM : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, |K a b| ≤ M)
    (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : ∀ᵐ p ∂P₁, p ∈ Icc (0:ℝ) 1) (hP₂ : ∀ᵐ p ∂P₂, p ∈ Icc (0:ℝ) 1) (lam c : ℝ)
    (h0 : 0 < lam) (h1 : lam < 1) (hm₁ : ∫ p, p ∂P₁ = lam) (hm₂ : ∫ p, p ∂P₂ = lam)
    (hc : ∀ α₁ ∈ Icc (0:ℝ) 1, ∀ a₁ ∈ Icc (0:ℝ) 1, ∀ b₁ ∈ Icc (0:ℝ) 1,
      ∀ α₂ ∈ Icc (0:ℝ) 1, ∀ a₂ ∈ Icc (0:ℝ) 1, ∀ b₂ ∈ Icc (0:ℝ) 1,
      α₁ * a₁ + (1 - α₁) * b₁ = lam → α₂ * a₂ + (1 - α₂) * b₂ = lam →
      α₁ * (α₂ * K a₁ a₂ + (1 - α₂) * K a₁ b₂) + (1 - α₁) * (α₂ * K b₁ a₂ + (1 - α₂) * K b₁ b₂)
        ≤ c) :
    ∫ p, ∫ q, K p q ∂P₂ ∂P₁ ≤ c := by sorry
end PriorAgnosticAgg
