-- Prove2me | Theorems.hex_f9.hex_70.Thm_RobustQueueRatio_SPStability_theorem_6_adjugate
-- name    : RobustQueueRatio.SPStability.theorem_6_adjugate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:06:24.802625+00:00
-- url     : https://prove2.me/theorems/f970a580-07c8-5aec-ba4e-b5ade8970f95
-- title:
--   Theorem 6 (adjugate form): $\det$ and $\operatorname{adj}$ are affine along a column segment
-- statement:
--   Let $B_1,B_2$ be real $J\times J$ matrices that agree outside column $k$, and for $t\in\mathbb R$ put $B(t)=tB_1+(1-t)B_2$. Then the determinant and the adjugate are affine along this segment:
--
--   $$
--   \det B(t)=t\det B_1+(1-t)\det B_2,\qquad \operatorname{adj}B(t)=t\,\operatorname{adj}B_1+(1-t)\operatorname{adj}B_2 .
--   $$
--
--   For ratio-matrix neighbours $\Delta_1,\Delta_2$ the matrices $R_{\Delta_i}^{-1}=CMQ\Delta_i$ differ in exactly one column, and $R_\Delta^{-1}$ is affine in $\Delta$. Since $R/\det R=B^{-1}\det B=\operatorname{adj}B$ for $B=R^{-1}$, the adjugate identity is exactly the second form of Theorem 6 of the source:
--
--   $$
--   \frac{R_{\Delta_3}}{\det R_{\Delta_3}}=\lambda\frac{R_{\Delta_1}}{\det R_{\Delta_1}}+(1-\lambda)\frac{R_{\Delta_2}}{\det R_{\Delta_2}},\qquad \Delta_3=\lambda\Delta_1+(1-\lambda)\Delta_2 .
--   $$
--
--   The determinant identity is the fact behind Lemma 3 of the source: if $\det B_1$ and $\det B_2$ have the same sign, then $B(t)$ is invertible for all $t\in[0,1]$.
--
--   **Formalization Note** The statement is in terms of $B=R^{-1}$ and holds for every real $t$, with no invertibility assumptions.
-- source:
--   Zhao, Gurvich & Hasenbein, A Hierarchical Approach to Robust Stability of Multiclass Queueing Networks, arXiv:2303.17746v3, Theorem 6 (p. 14) and its proof via Lemma 4 (pp. 26-27).

import Mathlib
open Matrix

namespace RobustQueueRatio.SPStability

theorem theorem_6_adjugate {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (t : ℝ) :
    (t • B₁ + (1 - t) • B₂).det = t * B₁.det + (1 - t) * B₂.det ∧
      (t • B₁ + (1 - t) • B₂).adjugate = t • B₁.adjugate + (1 - t) • B₂.adjugate := by sorry

end RobustQueueRatio.SPStability
