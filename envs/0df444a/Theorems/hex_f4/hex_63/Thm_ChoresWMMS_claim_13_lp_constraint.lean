-- Prove2me | Theorems.hex_f4.hex_63.Thm_ChoresWMMS_claim_13_lp_constraint
-- name    : ChoresWMMS.claim_13_lp_constraint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:53:03.695501+00:00
-- url     : https://prove2.me/theorems/f46336fb-d7b7-5c2d-bcb8-90dc19f41530
-- title:
--   Theorem 4 LP constraint: some agent of $G_p$ has ratio $\ge 2-\frac4\Delta+\beta_p-\beta_{p-1}$
-- statement:
--   This is the middle constraint of the linear program that closes the proof of Theorem 4 (Appendix C.1, pp. 33–34):
--
--   $$
--   \alpha_p\ \ge\ 2-\frac4\Delta+\beta_p-\beta_{p-1},\qquad \alpha_p=\max_{a\in G_p}\frac{v_p(X_a)}{w_p}.
--   $$
--
--   The paper justifies it as follows: "The estimates used in the above proof can also be used to capture the overall WMMS approximation ratio of $X$."
--
--   Let $0<\epsilon<1$, let $k>4/\epsilon^2$, and let $\Delta=2^k$. Let $X$ be a fractional allocation of the Theorem 4 instance with shares $\beta_i$ (the fraction of $M^2_{i+1}$ held by $G_i$), and let $2\le p\le k-1$. Assume, as Observations 1 and 2 provide in the paper:
--
--   1. $M^2_p$ is held only by agents of $G_{p-1}\cup G_p$;
--   2. $T_{p+1}$ is held only by agents of $G_p$.
--
--   Then some agent $a\in G_p$ has
--
--   $$
--   2-\frac{4}{\Delta}+\beta_p-\beta_{p-1}\ \le\ \frac{v_p(X_a)}{w_p},
--   $$
--
--   where $v_p(X_a)=\sum_e v_p(e)f(a,e)$ is the cost of $a$ under $X$. Consequently, $\alpha_p\ge 2-\frac4\Delta+\beta_p-\beta_{p-1}$.
--
--   **Formalization Note** `fracCost (thm4Instance k) X a` is $v_p(X_a)$ for $a\in G_p$, `T4.weight k p` is $w_p$, and `betaShare k X i` is $\beta_i$. The proof combines the platform theorems `ChoresWMMS.claim_13_step` (numerical estimate), `ChoresWMMS.claim_13_group_cost` (four-part cost bound), `ChoresWMMS.group_average_ratio` (max $\ge$ average) and `ChoresWMMS.thm4_instance_counts` ($W_p=2^{p-2}$).
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, pp. 33-34: proof of Claim 13 (induction step estimate) and the closing linear program 'α_i ≥ 2 - 4/Δ + β_i - β_{i-1}' with α_i = max_{a_{i,j} ∈ G_i} v_{i,j}(X_{i,j})/w_i.

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem claim_13_lp_constraint (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (X : FractionalAllocation (T4Agent k) (T4Item k)) (p : ℕ) (hp2 : 2 ≤ p) (hpk : p ≤ k - 1)
    (hzM : ∀ a e, T4.isM2 p e = true → T4.agentGroup a ≠ p - 1 → T4.agentGroup a ≠ p →
      X.f a e = 0)
    (hzT : ∀ a e, (T4.inB (p + 1) e = true ∧ T4.itemGroup e = p + 1) → T4.agentGroup a ≠ p →
      X.f a e = 0) :
    ∃ a, T4.agentGroup a = p ∧
      2 - 4 / (2 : ℝ) ^ k + betaShare k X p - betaShare k X (p - 1) ≤
        fracCost (thm4Instance k) X a / T4.weight k p := by sorry

end ChoresWMMS
