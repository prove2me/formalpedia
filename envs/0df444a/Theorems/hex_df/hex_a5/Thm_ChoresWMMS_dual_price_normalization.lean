-- Prove2me | Theorems.hex_df.hex_a5.Thm_ChoresWMMS_dual_price_normalization
-- name    : ChoresWMMS.dual_price_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:06:24.546454+00:00
-- url     : https://prove2.me/theorems/dfa5da98-5689-5c33-8c0f-b468ba510c07
-- title:
--   Dual of the load LP: clip prices to $p^+$, then $P\le\beta$ when $W\le1$ (Lemma 4.3)
-- statement:
--   Reduction of the dual of the load LP to nonnegative prices with $W\le1$ (proof of Lemma 4.3).
--
--   Let $E\subseteq N\times M$ be the set of eligible edges, let $c_{ih}\ge0$ be normalized costs and $w_i$ weights, and let $\beta\ge0$. Suppose the price inequality holds for nonnegative dual pairs: for all multipliers $\lambda_i\ge0$ and prices $p_h\ge0$ with
--   $$
--   p_h\le\lambda_i c_{ih}\qquad((i,h)\in E)\tag{4}
--   $$
--   one has $P=\sum_h p_h\le\beta W$, where $W=\sum_i\lambda_i w_i$. Now let $\lambda\ge0$ and $p$ be an arbitrary dual solution (prices of either sign) satisfying (4) and $W\le1$. Then:
--
--   1. the clipped prices $p_h^+=\max\{p_h,0\}$ still satisfy (4);
--   2. clipping cannot decrease the objective: $\sum_h p_h\le\sum_h p_h^+$;
--   3. $\sum_h p_h\le\beta$.
--
--   This is the step in the sufficiency proof of Lemma 4.3. There, the equality-constraint multipliers $p_h$ of the dual are initially unrestricted in sign. Replacing a negative $p_h$ by zero preserves the dual constraints, since costs and multipliers are nonnegative. So the hypothesis $P\le\beta W$ over nonnegative pairs bounds the dual optimum by $\beta$, and LP strong duality then gives $z^*\le\beta$.
--
--   **Formalization Note** Eligibility is an arbitrary relation `E : N → M → Prop`; the hypothesis is quantified over all nonnegative pairs satisfying (4).
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.3 (sufficiency), p. 6: 'where initially the equality-constraint multipliers p_h are unrestricted in sign. Because all costs and λ_i are nonnegative, replacing a negative p_h by zero preserves the dual constraints and cannot decrease its objective. We may therefore restrict attention to p_h ≥ 0. If every feasible price/multiplier pair satisfies P ≤ βW, every dual solution with W ≤ 1 has P ≤ β.'

import Mathlib

namespace ChoresWMMS

open Finset

theorem dual_price_normalization {N M : Type} [Fintype N] [Fintype M] (E : N → M → Prop) (c : N → M → ℝ)
    (hc : ∀ i h, 0 ≤ c i h) (w : N → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hcrit : ∀ (lam : N → ℝ) (p : M → ℝ), (∀ i, 0 ≤ lam i) → (∀ h, 0 ≤ p h) →
      (∀ i h, E i h → p h ≤ lam i * c i h) → ∑ h, p h ≤ β * ∑ i, lam i * w i)
    (lam : N → ℝ) (p : M → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hp : ∀ i h, E i h → p h ≤ lam i * c i h) (hW : ∑ i, lam i * w i ≤ 1) :
    (∀ i h, E i h → max (p h) 0 ≤ lam i * c i h) ∧ ∑ h, p h ≤ ∑ h, max (p h) 0 ∧
      ∑ h, p h ≤ β := by sorry

end ChoresWMMS
