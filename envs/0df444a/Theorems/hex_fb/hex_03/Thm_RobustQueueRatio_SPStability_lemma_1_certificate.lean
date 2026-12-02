-- Prove2me | Theorems.hex_fb.hex_03.Thm_RobustQueueRatio_SPStability_lemma_1_certificate
-- name    : RobustQueueRatio.SPStability.lemma_1_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:51:08.773783+00:00
-- url     : https://prove2.me/theorems/fb039bd1-3038-5630-a891-cae0832e09e6
-- title:
--   Lemma 1: a positive LP certificate implies Chen-S
-- statement:
--   Let $R$ be a real $J\times J$ matrix and $\theta\in\mathbb R^J$. For a partition $(a,b)$ of $\{1,\dots,J\}$ write $R_{ab}$ for the sub-matrix of $R$ with rows in $a$ and columns in $b$, and $R_b=R_{bb}$. Suppose the linear program (A.4) of the source has a feasible point with $\epsilon>0$. That is, there are
--
--   1. a vector $h\in\mathbb R^J$ with $h\ge e$ (all entries at least $1$),
--   2. a number $\epsilon>0$,
--   3. for every partition $(a,b)$ with $a\neq\emptyset$, a vector $\alpha_b\in\mathbb R^{|b|}$ with
--   $$
--   h_a^\top\theta_a-\alpha_b^\top\theta_b\le-\epsilon,\qquad h_a^\top R_{ab}\le\alpha_b^\top R_b\ \text{(componentwise)},
--   $$
--   4. for every nonempty $b$, a vector $\eta_b\in\mathbb R^{|b|}$ with $\eta_b\ge e_b$ and $\epsilon e_b\le R_b\eta_b$.
--
--   Then $(R,\theta)$ is Chen-S: $R$ is completely-S, and for every partition $(a,b)$ with $a\ne\emptyset$ and every $u\in\mathbb R^{|b|}_+$ with $\theta_b+R_bu=0$,
--   $$
--   h_a^\top\left[\theta_a+R_{ab}u\right]<0 .
--   $$
--
--   This is the per-policy content of Lemma 1 of the source: a strictly positive value of the LP (2.9) for a fixed ratio matrix certifies Chen-S, with the same weight vector $h$. The LP is linear in $(R,\theta)$, which is the form used in the source's proof of Theorem 5.
--
--   **Formalization Note** The multipliers $\alpha_b$ and $\eta_b$ are given as functions of the index set ($\alpha_{a^c}$ is indexed by $a$); only their entries on $b$ are used. The bound $\epsilon\le M$ of the source only keeps the LP bounded and is omitted.
-- source:
--   Zhao, Gurvich & Hasenbein, A Hierarchical Approach to Robust Stability of Multiclass Queueing Networks, arXiv:2303.17746v3, Lemma 1 (p. 11, LP (2.9)) and its proof in Appendix A (pp. 34-35, LPs (A.1)-(A.4)).

import Mathlib
import Definitions.hex_ea.hex_61.Def_RobustQueueRatio_SPStability_ChenS
open Matrix

namespace RobustQueueRatio.SPStability

theorem lemma_1_certificate {J : ℕ} (R : Matrix (Fin J) (Fin J) ℝ) (θ : Fin J → ℝ)
    (h : Fin J → ℝ) (hh : ∀ j, 1 ≤ h j) (ε : ℝ) (hε : 0 < ε)
    (α η : Finset (Fin J) → Fin J → ℝ)
    (hθ : ∀ a : Finset (Fin J), a.Nonempty →
      ∑ i ∈ a, h i * θ i - ∑ i ∈ aᶜ, α a i * θ i ≤ -ε)
    (hR : ∀ a : Finset (Fin J), a.Nonempty → ∀ j ∈ aᶜ,
      ∑ i ∈ a, h i * R i j ≤ ∑ i ∈ aᶜ, α a i * R i j)
    (hη₁ : ∀ b : Finset (Fin J), b.Nonempty → ∀ i ∈ b, 1 ≤ η b i)
    (hη₂ : ∀ b : Finset (Fin J), b.Nonempty → ∀ i ∈ b, ε ≤ ∑ j ∈ b, R i j * η b j) :
    IsChenS R θ := by sorry

end RobustQueueRatio.SPStability
