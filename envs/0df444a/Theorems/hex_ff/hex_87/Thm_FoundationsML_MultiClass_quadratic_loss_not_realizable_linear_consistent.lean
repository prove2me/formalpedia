-- Prove2me | Theorems.hex_ff.hex_87.Thm_FoundationsML_MultiClass_quadratic_loss_not_realizable_linear_consistent
-- name    : FoundationsML.MultiClass.quadratic_loss_not_realizable_linear_consistent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:05:41.831133+00:00
-- url     : https://prove2.me/theorems/ff87ffd3-6f41-5080-9cc3-0e46935bb538
-- title:
--   The quadratic loss $L_Q=-s_y+\tfrac12\sum_zs_z^2$ is not realizable $H$-consistent for linear scores: its minimizer misclassifies mass $1/5$ (Long–Servedio, Thm 10)
-- statement:
--   This is Theorem 10 of Long and Servedio (*Consistency versus realizable $H$-consistency for multiclass classification*, ICML 2013, Section 4), proved for the quadratic loss
--   $$
--   L_Q(y,s_1,\dots,s_k)=-s_y+\tfrac12\sum_{z=1}^ks_z^2,
--   $$
--   one of the two losses that the paper singles out ($\ell(x)=x^2/2$). For this loss the paper states an error lower bound of $1/5$. Zhang (2004) showed $L_Q$ to be consistent. The theorem shows that $L_Q$ is not realizable $H$-consistent for the class $H$ of linear scoring functions on $\mathbb R^2$.
--
--   **The source of Section 4.** There are $k=8$ classes. Let $w_i=(\cos\frac{2\pi i}8,\sin\frac{2\pi i}8)$ for $i=1,\dots,8$, written below with $r=\frac{\sqrt2}2$:
--   $$
--   w_1=(r,r),\ w_2=(0,1),\ w_3=(-r,r),\ w_4=(-1,0),\ w_5=(-r,-r),\ w_6=(0,-1),\ w_7=(r,-r),\ w_8=(1,0).
--   $$
--   The point $w_i$ has label $i$. The four *light points* $w_1,w_3,w_5,w_7$ each have probability $\alpha=1/20$. The four *heavy points* $w_2,w_4,w_6,w_8$ each have probability $1/4-\alpha=1/5$.
--
--   A linear scoring rule is a matrix $V$ with rows $v_z=(a_z,b_z)\in\mathbb R^2$, giving scores $s_z(x)=v_z\cdot x$. Its expected loss is
--   $$\Psi(V)=\sum_{j=1}^8P(w_j)\Big(-v_j\cdot w_j+\tfrac12\sum_{z=1}^8(v_z\cdot w_j)^2\Big).$$
--
--   **Statement.**
--
--   1. (Realizability.) The rule $v_z=w_z$ classifies every point correctly with a strict margin: $w_z\cdot w_j<w_j\cdot w_j$ for all $z\ne j$. The point probabilities are nonnegative and sum to $1$.
--   2. (The minimizer.) Let $v^\star_z=2P(w_z)\,w_z$. For every $V$,
--   $$\Psi(V)=\Psi(V^\star)+\tfrac14\sum_{z=1}^8\|v_z-v^\star_z\|^2 .$$
--   So $V^\star$ is the unique minimizer of $\Psi$ over linear scoring rules.
--   3. (Robust misclassification.) Every $V$ with $\Psi(V)\le\Psi(V^\star)+\frac1{1000}$, in particular $V^\star$, gives each light point $w_j$ ($j=1,3,5,7$) a strictly smaller score for its own label than for the neighbouring heavy label $j+1$:
--   $$v_j\cdot w_j<v_{j+1}\cdot w_j .$$
--   Hence every classifier $g(x)\in\operatorname{argmax}_zv_z\cdot x$ errs on all light points.
--   4. The light points have total probability $4\alpha=1/5$.
--
--   So the source is realizable by linear scores. Yet with $\varepsilon<1/5$, no $\delta>0$ (not even $\delta=0$) makes every $\delta$-minimizer of the $L_Q$-risk over $H$ have error at most $\varepsilon$. That is, $L_Q$ is not realizable $H$-consistent.
--
--   **Formalization Note.**
--
--   - Labels $1,\dots,8$ are `Fin 8` indices $0,\dots,7$, so the light points are $0,2,4,6$ and their neighbours are $1,3,5,7$.
--   - The source is finitely supported, so its expectation is written as the weighted sum $\Psi$.
--   - Rows of $V$ are given by two coordinate vectors $a,b\in\mathbb R^8$.
--   - The general case of Theorem 10 (any strictly convex $C^2$ function $\ell$, including the logistic $L_{\text{logit}}$) is not covered here.
-- source:
--   Long, Servedio, Consistency versus Realizable H-Consistency for Multiclass Classification, ICML 2013, PMLR 28(3):801-809, https://proceedings.mlr.press/v28/long13.pdf, Section 4: Theorem 10 for L_Q (l(x)=x^2/2), source (4) with k=8, w_i=(cos(2 pi i/8), sin(2 pi i/8)), alpha=1/20 for L_Q, Definition 11 (Psi), and the stated error lower bound 1/5

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem quadratic_loss_not_realizable_linear_consistent :
    let r : ℝ := Real.sqrt 2 / 2
    let c : Fin 8 → ℝ := ![r, 0, -r, -1, -r, 0, r, 1]
    let s : Fin 8 → ℝ := ![r, 1, r, 0, -r, -1, -r, 0]
    let p : Fin 8 → ℝ := ![1/20, 1/5, 1/20, 1/5, 1/20, 1/5, 1/20, 1/5]
    let score : (Fin 8 → ℝ) → (Fin 8 → ℝ) → Fin 8 → Fin 8 → ℝ := fun a b z j =>
      a z * c j + b z * s j
    let Ψ : (Fin 8 → ℝ) → (Fin 8 → ℝ) → ℝ := fun a b =>
      ∑ j, p j * (-(score a b j j) + (1/2) * ∑ z, (score a b z j) ^ 2)
    let aS : Fin 8 → ℝ := fun z => 2 * p z * c z
    let bS : Fin 8 → ℝ := fun z => 2 * p z * s z
    -- (I) the source is realizable by the linear scores v_z = w_z
    (∀ j z, z ≠ j → score c s z j < score c s j j) ∧
    (∑ j, p j = 1) ∧ (∀ j, 0 ≤ p j) ∧
    -- (II) the unique minimizer of the expected L_Q loss over linear scores
    (∀ a b, Ψ a b = Ψ aS bS + (1/4) * ∑ z, ((a z - aS z) ^ 2 + (b z - bS z) ^ 2)) ∧
    -- every 1/1000-minimizer misclassifies all four light points
    (∀ a b, Ψ a b ≤ Ψ aS bS + 1/1000 →
      ∀ j ∈ ({0, 2, 4, 6} : Finset (Fin 8)), score a b j j < score a b (j + 1) j) ∧
    (∑ j ∈ ({0, 2, 4, 6} : Finset (Fin 8)), p j = 1/5) := by sorry

end FoundationsML.MultiClass
