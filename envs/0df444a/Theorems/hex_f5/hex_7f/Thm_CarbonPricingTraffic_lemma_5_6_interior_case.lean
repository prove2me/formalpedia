-- Prove2me | Theorems.hex_f5.hex_7f.Thm_CarbonPricingTraffic_lemma_5_6_interior_case
-- name    : CarbonPricingTraffic.lemma_5_6_interior_case
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:11.916383+00:00
-- url     : https://prove2.me/theorems/f57f76a4-ca88-58c9-8962-8559e4288682
-- title:
--   Lemma 5.6 (proof): interior prices force $G(x)=B$
-- statement:
--   Let $WE(\lambda)$ denote the set of Wardrop equilibria for the price $\lambda$ and $G$ the total externality, and assume the monotonicity of Lemma 4.1:
--   $$
--   \lambda_1<\lambda_2,\ x_1\in WE(\lambda_1),\ x_2\in WE(\lambda_2)\ \Longrightarrow\ G(x_2)\le G(x_1).
--   $$
--   Let $\lambda_{\mathrm{lo}}<\lambda<\lambda'$. Suppose $y\in WE(\lambda_{\mathrm{lo}})$ satisfies $G(y)\le B$ and $x'\in WE(\lambda')$ satisfies $G(x')\ge B$. Then every $x\in WE(\lambda)$ satisfies
--   $$
--   G(x)=B ,
--   $$
--   and in particular $G(x)\le B$ and $\lambda\,(G(x)-B)=0$. Hence $(\lambda,x)$ is a market equilibrium whenever $\lambda\ge0$.
--
--   This is the "remaining case" $\underline\lambda<\lambda<\overline\lambda$ in the proof of Lemma 5.6. Prices strictly inside the interval of market equilibrium prices pin the externality of every equilibrium to exactly $B$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.6, p. 34 (the remaining case)

import Mathlib

namespace CarbonPricingTraffic

/-- **The interior case in the proof of Lemma 5.6** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 34). Assume the monotonicity of
Lemma 4.1: for `λ₁ < λ₂`, `x₁ ∈ WE(λ₁)` and `x₂ ∈ WE(λ₂)` we have `G(x₂) ≤ G(x₁)`. Let
`λ_lo < λ < λ'`, `y ∈ WE(λ_lo)` with `G(y) ≤ B`, and `x' ∈ WE(λ')` with `G(x') ≥ B`. Then
every `x ∈ WE(λ)` satisfies `G(x) = B`; together with `λ ≥ 0` this makes `(λ, x)` a market
equilibrium: `G(x) ≤ B` and `λ (G(x) - B) = 0`. -/
theorem lemma_5_6_interior_case {X : Type} (WE : ℝ → Set X) (G : X → ℝ)
    (hmono : ∀ l₁ l₂ : ℝ, l₁ < l₂ → ∀ x₁ ∈ WE l₁, ∀ x₂ ∈ WE l₂, G x₂ ≤ G x₁)
    (B llo l l' : ℝ) (h1 : llo < l) (h2 : l < l') (y : X) (hy : y ∈ WE llo) (hyB : G y ≤ B)
    (x' : X) (hx' : x' ∈ WE l') (hx'B : B ≤ G x') (x : X) (hx : x ∈ WE l) :
    G x = B ∧ G x ≤ B ∧ l * (G x - B) = 0 := by sorry

end CarbonPricingTraffic
