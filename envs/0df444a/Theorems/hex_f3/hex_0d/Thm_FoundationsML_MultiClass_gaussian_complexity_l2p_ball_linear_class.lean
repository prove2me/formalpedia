-- Prove2me | Theorems.hex_f3.hex_0d.Thm_FoundationsML_MultiClass_gaussian_complexity_l2p_ball_linear_class
-- name    : FoundationsML.MultiClass.gaussian_complexity_l2p_ball_linear_class
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:25:09.104608+00:00
-- url     : https://prove2.me/theorems/f30dfb63-3312-596d-9612-d8a4f08b462e
-- title:
--   Gaussian complexity of the $\ell_{2,p}$-ball linear multi-class class: $\mathbb E\sup\le\Lambda c^{1/p^*}(\sum_i\|x_i\|^2)^{1/2}$ for $p\ge2$
-- statement:
--   This bounds the Gaussian complexity of the linear multi-class hypothesis class with an $\ell_{2,p}$-norm constraint, for $p\ge2$. It is the core estimate behind the data-dependent bound of Lei, Dogan, Zhou and Kloft for $\ell_p$-norm multi-class SVMs (Corollary 3).
--
--   Let $x_1,\dots,x_n\in\mathbb R^d$ be feature vectors, $c\ge1$ the number of classes, $p\ge2$, and $\Lambda\ge0$. A hypothesis is a tuple $w=(w_1,\dots,w_c)$ of vectors $w_j\in\mathbb R^d$, which scores class $j$ at $x$ by $\langle w_j,x\rangle$. Its norm is $\|w\|_{2,p}=\big(\sum_j\|w_j\|_2^p\big)^{1/p}$. Let $(g_{ij})_{i\le n,\,j\le c}$ be independent standard Gaussian variables, and let $p^*=p/(p-1)$ be the conjugate exponent. Then
--   $$
--   \mathbb E\sup_{\|w\|_{2,p}\le\Lambda}\ \sum_{i=1}^n\sum_{j=1}^cg_{ij}\langle w_j,x_i\rangle\ \le\ \Lambda\,c^{1/p^*}\Big(\sum_{i=1}^n\|x_i\|_2^2\Big)^{1/2}.
--   $$
--
--   With a kernel, $\|x_i\|_2^2=K(x_i,x_i)$, and the right-hand side is the term $\Lambda\,c^{1/q^*}\big[\sum_iK(x_i,x_i)\big]^{1/2}$ of the paper's bound (15) at $q=p$. In the regime $p\ge2$ this bound holds without the factor $\sqrt{q^*}$ that the paper obtains from the Khintchine–Kahane inequality. Taking $p$ close to $1$ makes $c^{1/p^*}$ close to $1$, which is the source of the mild class-size dependence of $\ell_p$-norm MC-SVMs.
--
--   **Formalization Note** The supremum is `⨆` over the subtype of feasible $w$ (columns in `EuclideanSpace ℝ (Fin d)`), and the Gaussian vector has law `Measure.pi (fun _ => gaussianReal 0 1)` on $\mathbb R^{\{1..n\}\times\{1..c\}}$. The exponent $1/p^*$ is written $1-1/p$.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 6.1, Proof of Corollary 3, eq. (40) combined with the dual-norm form (14) of Theorem 2, p. 26 (case q = p >= 2)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset
theorem gaussian_complexity_l2p_ball_linear_class {n c d : ℕ} (hc : 1 ≤ c) (x : Fin n → EuclideanSpace ℝ (Fin d)) (p Λ : ℝ)
    (hp : 2 ≤ p) (hΛ : 0 ≤ Λ) :
    ∫ ω, (⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
        ∑ i, ∑ j, ω (i, j) * inner ℝ (w.1 j) (x i))
        ∂(Measure.pi fun _ : Fin n × Fin c => gaussianReal 0 1) ≤
      Λ * (c : ℝ) ^ (1 - 1 / p) * Real.sqrt (∑ i, ‖x i‖ ^ 2) := by sorry

end FoundationsML.MultiClass
