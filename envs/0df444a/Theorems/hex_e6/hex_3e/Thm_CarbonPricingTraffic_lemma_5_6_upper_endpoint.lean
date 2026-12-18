-- Prove2me | Theorems.hex_e6.hex_3e.Thm_CarbonPricingTraffic_lemma_5_6_upper_endpoint
-- name    : CarbonPricingTraffic.lemma_5_6_upper_endpoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:18.936144+00:00
-- url     : https://prove2.me/theorems/e63ea4ed-dbb6-5a3a-83ed-946c842a5988
-- title:
--   Lemma 5.6 (proof): the upper endpoint $\overline\lambda$ lies in $L([B,\infty))\cap L([0,B])$
-- statement:
--   Let $WE(\lambda)$ be the set of Wardrop equilibria at price $\lambda$, let $G$ be the total externality, let $B$ be the budget, and set
--   $$
--   L([0,B])=\{\lambda\ge0\mid\exists x\in WE(\lambda):G(x)\le B\},\qquad L([B,\infty))=\{\lambda\ge0\mid\exists x\in WE(\lambda):G(x)\ge B\}.
--   $$
--   Assume:
--
--   1. $WE(\lambda)\neq\emptyset$ for every $\lambda\ge0$;
--   2. $L([B,\infty))$ and $L([0,B])$ are closed, as in Claim 5.1;
--   3. $L([B,\infty))$ is bounded above;
--   4. the upper endpoint $\overline\lambda=\sup\bigl(L([B,\infty))\cup\{0\}\bigr)$ is positive.
--
--   Then:
--
--   1. $\overline\lambda=\max L([B,\infty))$, that is, $\overline\lambda\in L([B,\infty))$;
--   2. $(\overline\lambda,\infty)\subseteq L([0,B])$;
--   3. $\overline\lambda\in L([0,B])$: some $z\in WE(\overline\lambda)$ satisfies $G(z)\le B$.
--
--   This is the case $\lambda=\overline\lambda>0$ in the second direction of the proof of Lemma 5.6. It shows that a finite positive upper endpoint admits equilibria on both sides of the budget, so $\overline\lambda$ is itself a market-equilibrium price.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.6, p. 34 (case lambda = overline-lambda > 0)

import Mathlib

namespace CarbonPricingTraffic

/-- **The upper-endpoint case in the proof of Lemma 5.6** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 34). Assume `WE(λ) ≠ ∅` for all
`λ ≥ 0`, and that `L([B,∞)) = {λ ≥ 0 | ∃ x ∈ WE(λ), G(x) ≥ B}` and
`L([0,B]) = {λ ≥ 0 | ∃ x ∈ WE(λ), G(x) ≤ B}` are closed (Claim 5.1). If `L([B,∞))` is bounded
above and `λ_hi = sup (L([B,∞)) ∪ {0}) > 0`, then `λ_hi = max L([B,∞))`, every price above `λ_hi`
lies in `L([0,B])`, and `λ_hi ∈ L([0,B])`. -/
theorem lemma_5_6_upper_endpoint {X : Type} (WE : ℝ → Set X) (G : X → ℝ) (B : ℝ)
    (hne : ∀ l, 0 ≤ l → (WE l).Nonempty)
    (hclosedUp : IsClosed {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x})
    (hclosedDown : IsClosed {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, G x ≤ B})
    (hbdd : BddAbove {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x})
    (hpos : 0 < sSup ({l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ∪ {0})) :
    sSup ({l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ∪ {0}) ∈
        {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ∧
      Set.Ioi (sSup ({l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ∪ {0})) ⊆
        {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, G x ≤ B} ∧
      ∃ z ∈ WE (sSup ({l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ∪ {0})), G z ≤ B := by sorry

end CarbonPricingTraffic
