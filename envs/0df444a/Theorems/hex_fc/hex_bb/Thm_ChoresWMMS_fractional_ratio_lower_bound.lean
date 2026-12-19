-- Prove2me | Theorems.hex_fc.hex_bb.Thm_ChoresWMMS_fractional_ratio_lower_bound
-- name    : ChoresWMMS.fractional_ratio_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:01:50.556237+00:00
-- url     : https://prove2.me/theorems/fcbbe4ad-d6dc-553e-983d-dd9ecad290d8
-- title:
--   Theorem 4 conclusion: a normalized fractional allocation has some agent with ratio $>2-\epsilon$
-- statement:
--   This is the concluding step of the proof of Theorem 4 (Appendix C.1, p. 34): "the approximation ratio of $X$ cannot be lower than $2-\epsilon$". It is stated for any fractional allocation that has the structure the paper establishes beforehand.
--
--   Let $0<\epsilon<1$, let $k>4/\epsilon^2$, and let $\Delta=2^k$. Let $X$ be a fractional allocation of the Theorem 4 instance with shares $\beta_i$, the fraction of $M^2_{i+1}$ held by $G_i$. Assume:
--
--   1. for every $2\le p\le k-1$, the items of $M^2_p$ are held only by agents of $G_{p-1}\cup G_p$, and the items of $T_{p+1}$ only by agents of $G_p$ (Observations 1 and 2);
--   2. $\beta_i<1$ for every $1\le i\le k-1$ (Claim 13).
--
--   Then some agent $a$, say in group $G_i$, has
--
--   $$
--   \frac{v_i(X_a)}{w_i}\ >\ 2-\frac4\Delta-\frac1{k-2}\qquad\text{and}\qquad \frac{v_i(X_a)}{w_i}\ >\ 2-\epsilon .
--   $$
--
--   In particular, $X$ is not $(2-\epsilon)$-approximate. Combined with Observations 1 and 2 and Claim 13, this is what rules out a $(2-\epsilon)$-WMMS allocation in Theorem 4.
--
--   **Formalization Note** `fracCost (thm4Instance k) X a / T4.weight k (T4.agentGroup a)` is the unfairness ratio $v_i(X_a)/w_i$ of agent $a$, and `betaShare k X i` is $\beta_i$. The proof combines the platform theorems `ChoresWMMS.claim_13_lp_constraint` (the linear program's middle constraints) and `ChoresWMMS.theorem_4_final_step` (the telescoping argument and the $\epsilon$-estimate).
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, p. 34: 'Therefore, the WMMS approximation ratio is greater than 2 - 4/Δ - 1/(k-2) ≥ ... > 2 - ε. In conclusion, we have shown that the approximation ratio of X cannot be lower than 2 - ε'.

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem fractional_ratio_lower_bound (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (X : FractionalAllocation (T4Agent k) (T4Item k))
    (hzM : ∀ p, 2 ≤ p → p ≤ k - 1 → ∀ a e, T4.isM2 p e = true → T4.agentGroup a ≠ p - 1 →
      T4.agentGroup a ≠ p → X.f a e = 0)
    (hzT : ∀ p, 2 ≤ p → p ≤ k - 1 → ∀ a e, (T4.inB (p + 1) e = true ∧ T4.itemGroup e = p + 1) →
      T4.agentGroup a ≠ p → X.f a e = 0)
    (hβ1 : ∀ i, 1 ≤ i → i ≤ k - 1 → betaShare k X i < 1) :
    ∃ a, 2 - 4 / (2 : ℝ) ^ k - 1 / ((k : ℝ) - 2) <
        fracCost (thm4Instance k) X a / T4.weight k (T4.agentGroup a) ∧
      2 - ε < fracCost (thm4Instance k) X a / T4.weight k (T4.agentGroup a) := by sorry

end ChoresWMMS
