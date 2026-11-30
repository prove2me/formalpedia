-- Prove2me | Theorems.hex_fc.hex_49.Thm_FoundationsML_MultiClass_pairwise_comparison_minimizer_order_preserving
-- name    : FoundationsML.MultiClass.pairwise_comparison_minimizer_order_preserving
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:24:09.687564+00:00
-- url     : https://prove2.me/theorems/fc495b2c-549e-5bf2-aba2-210f225ac02c
-- title:
--   Pairwise-comparison risk minimizers are order preserving: $q_i<q_j\Rightarrow f_i\le f_j$, strictly if $\varphi'(0)<0$ (Zhang, Thm 5)
-- statement:
--   This is Theorem 5 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.1): minimizers of the pairwise-comparison risk preserve the order of the class probabilities. The pairwise-comparison method is the Weston–Watkins multi-class SVM when $\varphi$ is the hinge loss. It is also the $F_{\mathrm{sum}}$ objective of multi-class DeepBoost (Kuznetsov, Mohri and Syed, NIPS 2014) when $\varphi(v)=\Phi(1-v)$.
--
--   **Setting.** Let $\varphi:\mathbb R\to\mathbb R$ be non-increasing with $\varphi(z)<\varphi(-z)$ for every $z>0$. For a vector of class weights $q\in\mathbb R^K$ (in Zhang's setting, the conditional class probabilities) and scores $f\in\mathbb R^K$, the pairwise-comparison risk, Eq. (10), is
--   $$
--   W(q,f)=\sum_{c=1}^Kq_c\sum_{k=1}^K\varphi(f_c-f_k).
--   $$
--
--   **Statement.** Let $f$ minimize $W(q,\cdot)$ over $\mathbb R^K$, and let $q_i<q_j$. Then:
--
--   1. $f_i\le f_j$;
--   2. if, moreover, $\varphi$ is differentiable with $\varphi'(0)<0$, then $f_i<f_j$.
--
--   So the label with the larger conditional probability never receives a smaller score at an optimum, and with a differentiable loss it receives a strictly larger one. The argmax of an optimal score vector is therefore always a Bayes label. This is the order-preserving property behind Zhang's consistency result (his Theorem 6). For the hinge loss, which is not differentiable, ties can occur, as in Zhang's Proposition 29.
--
--   **Formalization Note.** Minimality is stated over all score vectors $g\in\mathbb R^K$. No sign condition on $q$ is needed.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.1, Eq. (10) and Theorem 5 (phi non-increasing with phi(z) < phi(-z) for z > 0; strict part for differentiable phi with phi'(0) < 0)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem pairwise_comparison_minimizer_order_preserving {K : ℕ} (φ : ℝ → ℝ) (hφm : Antitone φ) (hφs : ∀ z, 0 < z → φ z < φ (-z))
    (q : Fin K → ℝ) (f : Fin K → ℝ)
    (hmin : ∀ g : Fin K → ℝ, ∑ c, q c * ∑ k, φ (f c - f k) ≤ ∑ c, q c * ∑ k, φ (g c - g k))
    (i j : Fin K) (hij : q i < q j) :
    f i ≤ f j ∧
    ((∀ z, DifferentiableAt ℝ φ z) → deriv φ 0 < 0 → f i < f j) := by sorry

end FoundationsML.MultiClass
