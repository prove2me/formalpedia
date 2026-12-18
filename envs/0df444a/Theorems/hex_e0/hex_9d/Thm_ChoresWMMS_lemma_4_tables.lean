-- Prove2me | Theorems.hex_e0.hex_9d.Thm_ChoresWMMS_lemma_4_tables
-- name    : ChoresWMMS.lemma_4_tables
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:03:18.19722+00:00
-- url     : https://prove2.me/theorems/e09d24fb-9e4b-53ea-aef2-0adfe370ccbf
-- title:
--   Lemma 4, Tables 8–9: atomic bundles and the eight candidate allocations
-- statement:
--   These are Tables 8 and 9 in the proof of Lemma 4 (Appendix D.1): the atomic-bundle decomposition behind the two-agent algorithm.
--
--   Consider two agents with weights $w_1,w_2>0$ and nonnegative additive costs $v_1,v_2$ on a finite item set $M$. Let $\{B_1,B_2\}$ be a partition of $M$ with $v_1(B_1)=w_1$ and $v_1(B_2)=w_2$, and let $\{C_1,C_2\}$ be a partition with $v_2(C_1)=w_1$ and $v_2(C_2)=w_2$. By Theorem 1 one may assume these normalized WMMS-defining partitions. Form the four atomic bundles $X_{j,l}=B_j\cap C_l$. Then there are coefficients $0\le a,b,c,d\le1$ such that:
--
--   **Table 8.**
--
--   | | $X_{1,1}$ | $X_{1,2}$ | $X_{2,1}$ | $X_{2,2}$ |
--   |---|---|---|---|---|
--   | $a_1$ | $aw_1$ | $(1-a)w_1$ | $dw_2$ | $(1-d)w_2$ |
--   | $a_2$ | $bw_1$ | $(1-c)w_2$ | $(1-b)w_1$ | $cw_2$ |
--
--   **Table 9.** The eight candidate allocations have the following costs.
--
--   | ID | $A_1$ | $A_2$ | $v_1(A_1)$ | $v_2(A_2)$ |
--   |---|---|---|---|---|
--   | 1 | $X_{1,1}\cup X_{1,2}$ | $X_{2,1}\cup X_{2,2}$ | $w_1$ | $(1-b)w_1+cw_2$ |
--   | 2 | $X_{1,1}\cup X_{2,1}$ | $X_{1,2}\cup X_{2,2}$ | $aw_1+dw_2$ | $w_2$ |
--   | 3 | $X_{1,1}\cup X_{2,2}$ | $X_{1,2}\cup X_{2,1}$ | $aw_1+(1-d)w_2$ | $(1-b)w_1+(1-c)w_2$ |
--   | 4 | $X_{1,2}\cup X_{2,1}$ | $X_{1,1}\cup X_{2,2}$ | $(1-a)w_1+dw_2$ | $bw_1+cw_2$ |
--   | 5 | $X_{1,2}\cup X_{2,2}$ | $X_{1,1}\cup X_{2,1}$ | $(1-a)w_1+(1-d)w_2$ | $w_1$ |
--   | 6 | $X_{2,1}\cup X_{2,2}$ | $X_{1,1}\cup X_{1,2}$ | $w_2$ | $bw_1+(1-c)w_2$ |
--   | 7 | $X_{1,1}\cup X_{1,2}\cup X_{2,2}$ | $X_{2,1}$ | $w_1+(1-d)w_2$ | $(1-b)w_1$ |
--   | 8 | $X_{1,2}\cup X_{2,1}\cup X_{2,2}$ | $X_{1,1}$ | $(1-a)w_1+w_2$ | $bw_1$ |
--
--   These are the quantities that Lemma 4's linear program optimizes over.
--
--   **Formalization Note.** The partitions are maps $B,C:M\to\{0,1\}$, with index $0$ for $B_1,C_1$. A bundle cost $v(S)$ is the sum $\sum_e[e\in S]\,v(e)$, and $e\in X_{j,l}$ is written `B e = j ∧ C e = l`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix D.1, p. 35, Table 8 (values for atomic bundles) and Table 9 (candidate allocations)

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

namespace ChoresWMMS

theorem lemma_4_tables {M : Type} [Fintype M] (v₁ v₂ : M → ℝ) (hv₁ : ∀ e, 0 ≤ v₁ e) (hv₂ : ∀ e, 0 ≤ v₂ e)
    (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (B C : M → Fin 2)
    (hB0 : (∑ e, if B e = 0 then v₁ e else 0) = w₁) (hB1 : (∑ e, if B e = 1 then v₁ e else 0) = w₂)
    (hC0 : (∑ e, if C e = 0 then v₂ e else 0) = w₁) (hC1 : (∑ e, if C e = 1 then v₂ e else 0) = w₂) :
    ∃ a b c d : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1 ∧
      (∑ e, if (B e = 0 ∧ C e = 0) then v₁ e else 0) = a * w₁ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) then v₁ e else 0) = (1 - a) * w₁ ∧
      (∑ e, if (B e = 1 ∧ C e = 0) then v₁ e else 0) = d * w₂ ∧
      (∑ e, if (B e = 1 ∧ C e = 1) then v₁ e else 0) = (1 - d) * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) then v₂ e else 0) = b * w₁ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) then v₂ e else 0) = (1 - c) * w₂ ∧
      (∑ e, if (B e = 1 ∧ C e = 0) then v₂ e else 0) = (1 - b) * w₁ ∧
      (∑ e, if (B e = 1 ∧ C e = 1) then v₂ e else 0) = c * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 0 ∧ C e = 1) then v₁ e else 0) = w₁ ∧
      (∑ e, if (B e = 1 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₂ e else 0) = (1 - b) * w₁ + c * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 0) then v₁ e else 0) = a * w₁ + d * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 1) then v₂ e else 0) = w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = a * w₁ + (1 - d) * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 0) then v₂ e else 0) = (1 - b) * w₁ + (1 - c) * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 0) then v₁ e else 0) = (1 - a) * w₁ + d * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₂ e else 0) = b * w₁ + c * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = (1 - a) * w₁ + (1 - d) * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 0) then v₂ e else 0) = w₁ ∧
      (∑ e, if (B e = 1 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 0 ∧ C e = 1) then v₂ e else 0) = b * w₁ + (1 - c) * w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) ∨ (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = w₁ + (1 - d) * w₂ ∧
      (∑ e, if (B e = 1 ∧ C e = 0) then v₂ e else 0) = (1 - b) * w₁ ∧
      (∑ e, if (B e = 0 ∧ C e = 1) ∨ (B e = 1 ∧ C e = 0) ∨ (B e = 1 ∧ C e = 1) then v₁ e else 0) = (1 - a) * w₁ + w₂ ∧
      (∑ e, if (B e = 0 ∧ C e = 0) then v₂ e else 0) = b * w₁ := by sorry

end ChoresWMMS
