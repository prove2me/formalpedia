-- Prove2me | Theorems.hex_ea.hex_05.Thm_ChoresWMMS_claim_13_beta_one
-- name    : ChoresWMMS.claim_13_beta_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:04:52.071315+00:00
-- url     : https://prove2.me/theorems/ea055903-fdac-59b9-9b00-aa6fcc84428d
-- title:
--   Claim 13 contradictions: $0\le\beta_i\le1$, and $\beta_1=1$ or $\beta_p=1$ forces a ratio $>2-\epsilon$
-- statement:
--   These are the contradiction steps in the proof of Claim 13, $\beta_i<1$ (Appendix C.1, p. 33). Each says that a full share $\beta=1$ forces some agent above the ratio $2-\epsilon$.
--
--   Let $0<\epsilon<1$, let $k>4/\epsilon^2$, and let $\Delta=2^k$. Let $X$ be a fractional allocation of the Theorem 4 instance, and let $\beta_i$ be the fraction of $M^2_{i+1}$ held by $G_i$.
--
--   1. **Range of the shares.** For every $1\le i\le k-1$, $0\le\beta_i\le1$.
--   2. **Base case.** Suppose $B_2$ is held only by $G_1$ (Observation 1). If $\beta_1=1$, then some agent $a\in G_1$ has
--   $$
--   \frac{v_1(X_a)}{w_1}>2-\epsilon .
--   $$
--   3. **Induction step.** Let $2\le p\le k-1$. Suppose $M^2_p$ is held only by $G_{p-1}\cup G_p$ and $T_{p+1}$ only by $G_p$ (Observations 1 and 2 under the induction hypothesis). If $\beta_p=1$, then some agent $a\in G_p$ has
--   $$
--   \frac{v_p(X_a)}{w_p}>2-\epsilon .
--   $$
--
--   The paper puts it this way: "when $\beta_1=1$, $\frac32-\frac1{3n_2}+\frac{\beta_1}2>\dots>2-\epsilon$, which contradicts the assumption that $X$ performs better than $(2-\epsilon)$-WMMS", and "When $\beta_p=1$, the approximation ratio contradicts the assumption because $\frac4\Delta=\frac4{2^k}\le\frac4{k^2}<\frac{\epsilon^4}4<\epsilon$."
--
--   **Formalization Note** `betaShare k X i` is $\beta_i$, `fracCost (thm4Instance k) X a` is the cost of $a$ under $X$, and `T4.weight k i` is $w_i$. The proof uses the platform theorems `ChoresWMMS.claim_13_lp_first`, `ChoresWMMS.claim_13_lp_constraint`, `ChoresWMMS.claim_13_epsilon_chain` and `ChoresWMMS.thm4_instance_counts`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, proof of Claim 13, p. 33: base case 'when β_1 = 1, ... > 2 - ε, which contradicts the assumption that X performs better than (2-ε)-WMMS' and induction step 'When β_p = 1, the approximation ratio contradicts the assumption because 4/Δ = 4/2^k <= 4/k^2 < ε^4/4 < ε'.

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem claim_13_beta_one (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (X : FractionalAllocation (T4Agent k) (T4Item k)) :
    (∀ i, 1 ≤ i → i + 1 ≤ k → 0 ≤ betaShare k X i ∧ betaShare k X i ≤ 1) ∧
    ((∀ a e, T4.inB 2 e = true → T4.agentGroup a ≠ 1 → X.f a e = 0) →
      betaShare k X 1 = 1 →
      ∃ a, T4.agentGroup a = 1 ∧ 2 - ε < fracCost (thm4Instance k) X a / T4.weight k 1) ∧
    (∀ p, 2 ≤ p → p ≤ k - 1 →
      (∀ a e, T4.isM2 p e = true → T4.agentGroup a ≠ p - 1 → T4.agentGroup a ≠ p →
        X.f a e = 0) →
      (∀ a e, (T4.inB (p + 1) e = true ∧ T4.itemGroup e = p + 1) → T4.agentGroup a ≠ p →
        X.f a e = 0) →
      betaShare k X p = 1 →
      ∃ a, T4.agentGroup a = p ∧ 2 - ε < fracCost (thm4Instance k) X a / T4.weight k p) := by sorry

end ChoresWMMS
