-- Prove2me | Theorems.hex_fe.hex_67.Thm_RobustQueueRatio_SPStability_chenS_lift
-- name    : RobustQueueRatio.SPStability.chenS_lift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:56:18.44405+00:00
-- url     : https://prove2.me/theorems/fe673584-d0a1-5ae2-aee7-4c64ce0877c3
-- title:
--   Lift lemma: Chen certificates propagate along a column segment
-- statement:
--   Let $B_1,B_2$ be real $J\times J$ matrices that agree outside column $k$, let $p\in\mathbb R^J$, and put $B(t)=tB_1+(1-t)B_2$ for $t\in[0,1]$. Assume that for every $t\in[0,1]$ the matrix $B(t)$ is invertible and $B(t)^{-1}$ is completely-$\mathcal S$. For $h\in\mathbb R^J$ and $c\in\mathbb R$ write $h[k\mapsto c]$ for the vector $h$ with its $k$-th entry replaced by $c$. A *certificate* for $(B,p)$ means a Chen certificate in workload coordinates: $\sum_i h_iy_i<0$ for every $y$ that vanishes off a nonempty set $a$ and satisfies $(By)_a=p_a$, $(By)_{a^{\mathrm c}}\ge p_{a^{\mathrm c}}$.
--
--   **Theorem (lift lemma).** Suppose $h\in\mathbb R^J$ and $\kappa_1,\kappa_2\in\mathbb R$ are such that $h[k\mapsto\kappa_1]$ is a certificate for $(B_1,p)$ and $h[k\mapsto\kappa_2]$ is a certificate for $(B_2,p)$. Then for every $\lambda\in[0,1]$
--   $$
--   h\big[k\mapsto \lambda\kappa_1+(1-\lambda)\kappa_2\big]\ \text{ is a certificate for } (B(\lambda),p).
--   $$
--
--   So a pair of endpoint Chen certificates that share all coordinates except the $k$-th one propagates to the whole segment, with the $k$-th weight interpolated linearly. Together with a shared-certificate result, this proves that Chen-$\mathcal S$ is preserved along segments between ratio-matrix neighbours (Theorem 5(ii) of the source): for neighbours $\Delta_1,\Delta_2$, the matrices $CMQ\Delta_1$ and $CMQ\Delta_2$ differ in one column, and $CMQ\Delta$ is affine in $\Delta$.
--
--   **Formalization Note** The certificate predicate is the definition `IsWorkloadChenCert`; no positivity of $h$ or of $\kappa_1,\kappa_2$ is needed. Completely-$\mathcal S$ along the whole segment is used only to bound the sets of points involved.
-- source:
--   Zhao, Gurvich & Hasenbein, A Hierarchical Approach to Robust Stability of Multiclass Queueing Networks, arXiv:2303.17746v3: Definition 5 (p. 10), Theorem 5(ii) (p. 13), Theorem 6 (p. 14), proof of Theorem 5 (pp. 27-29). Auxiliary lemma for Theorem 5(ii): the proof in the source (p. 29) is only sketched ('we omit the details'); this is one step of a corrected proof.

import Mathlib
import Definitions.hex_ea.hex_61.Def_RobustQueueRatio_SPStability_ChenS
import Definitions.hex_e1.hex_9a.Def_RobustQueueRatio_SPStability_WorkloadChenCert
open Matrix

namespace RobustQueueRatio.SPStability

theorem chenS_lift {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (p : Fin J → ℝ)
    (hB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsUnit (t • B₁ + (1 - t) • B₂).det ∧ IsCompletelyS (t • B₁ + (1 - t) • B₂)⁻¹)
    (h : Fin J → ℝ) (κ₁ κ₂ : ℝ)
    (hc₁ : IsWorkloadChenCert B₁ p (Function.update h k κ₁))
    (hc₂ : IsWorkloadChenCert B₂ p (Function.update h k κ₂))
    (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    IsWorkloadChenCert (lam • B₁ + (1 - lam) • B₂) p
      (Function.update h k (lam * κ₁ + (1 - lam) * κ₂)) := by sorry

end RobustQueueRatio.SPStability
