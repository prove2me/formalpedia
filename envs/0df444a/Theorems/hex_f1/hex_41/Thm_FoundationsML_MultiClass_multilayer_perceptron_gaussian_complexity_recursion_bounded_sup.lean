-- Prove2me | Theorems.hex_f1.hex_41.Thm_FoundationsML_MultiClass_multilayer_perceptron_gaussian_complexity_recursion_bounded_sup
-- name    : FoundationsML.MultiClass.multilayer_perceptron_gaussian_complexity_recursion_bounded_sup
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:43:51.407855+00:00
-- url     : https://prove2.me/theorems/f1410d81-2a9f-5244-b589-632a2a397232
-- title:
--   Theorem 13 Remark, multilayer perceptrons: $\mathbb E\sup_{\mathcal M_l}|\cdot|\le\prod_j2L_jA_j\,\mathbb E\sup_{\mathcal M_0}|\cdot|$ ($\prod_jL_jA_j$ for odd $\sigma_j$)
-- statement:
--   This is the multilayer-perceptron case of the Gaussian-complexity recursion in the Remark after Theorem 13 of Koltchinskii and Panchenko. When the neurons of each layer are linked only to the neurons of the previous layer, the factor $\prod_j(2L_jA_j+1)$ improves to $\prod_j2L_jA_j$, and to $\prod_jL_jA_j$ for odd sigmoids. Here the Gaussian complexity is the expectation of the genuine supremum over a bounded class.
--
--   Fix $n\ge1$ sample points and represent every function by its vector of values $v=(f(X_1),\dots,f(X_n))\in\mathbb R^n$. For a bounded set $V\subseteq\mathbb R^n$ let
--   $$
--   G(V)=\mathbb E_g\sup_{v\in V}\Big|\frac1n\sum_{i=1}^ng_iv_i\Big| ,
--   $$
--   where $g_1,\dots,g_n$ are i.i.d. standard Gaussian variables.
--
--   For $j\ge1$ let $\sigma_j:\mathbb R\to\mathbb R$ be $L_j$-Lipschitz and let $L_j,A_j\ge0$. Let $\mathcal M_0\subseteq\mathbb R^n$ be bounded, and define the layers of a multilayer perceptron recursively by
--   $$
--   \mathcal M_j=\Big\{\sigma_j\circ u:\ u\in A_j\,\mathrm{conv}\big(\mathcal M_{j-1}\cup(-\mathcal M_{j-1})\cup\{0\}\big)\Big\},
--   $$
--   that is, $\sigma_j$ applied coordinatewise to combinations $\sum_kw_kh_k$ with $h_k\in\mathcal M_{j-1}$ and $\sum_k|w_k|\le A_j$. Then for every $l\ge0$:
--
--   1. if $\sigma_j(0)=0$ for all $j$, then
--   $$
--   G(\mathcal M_l)\le\prod_{j=1}^l2L_jA_j\;G(\mathcal M_0);
--   $$
--   2. if every $\sigma_j$ is odd, then
--   $$
--   G(\mathcal M_l)\le\prod_{j=1}^lL_jA_j\;G(\mathcal M_0).
--   $$
--
--   A variant using the supremum over finite subfamilies is [multilayer_perceptron_gaussian_complexity_recursion](p2m:theorem/a575e261-127d-5305-9c04-101a4883d78c). Here the bound is for the expectation of the supremum itself.
--
--   **Formalization Note** The supremum is `⨆ v : V`. The layers are given by the recursion hypothesis `hrec`, using `convexHull` and pointwise scalar multiplication of sets. Item 1 needs $\sigma_j(0)=0$: without it the zero combination contributes $\sigma_j(0)\,n^{-1}\sum_ig_i$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, Remark after Theorem 13, p. 30 ('in the case of multilayer perceptrons ... the factor ... can be replaced by prod (2 L_j A_j) ... and in the case of multilayer perceptrons prod L_j A_j' for odd sigmoids), via eqs. (6.2)-(6.3), p. 30

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset
open scoped Pointwise
theorem multilayer_perceptron_gaussian_complexity_recursion_bounded_sup (n : ℕ) (hn : 0 < n) (σ : ℕ → ℝ → ℝ) (Lc A : ℕ → ℝ)
    (hL : ∀ j, 0 ≤ Lc j) (hA : ∀ j, 0 ≤ A j)
    (hσL : ∀ j u v, |σ j u - σ j v| ≤ Lc j * |u - v|)
    (H : ℕ → Set (Fin n → ℝ)) (hH0 : Bornology.IsBounded (H 0))
    (hrec : ∀ j, H (j + 1) =
      (fun v : Fin n → ℝ => fun i => σ (j + 1) (v i)) '' (A (j + 1) • convexHull ℝ (H j ∪ -H j ∪ {0})))
    (l : ℕ) :
    ((∀ j, σ j 0 = 0) →
      ∫ g, (⨆ v : H l, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
        (∏ j ∈ range l, (2 * Lc (j + 1) * A (j + 1))) *
          ∫ g, (⨆ v : H 0, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∧
    ((∀ j u, σ j (-u) = -σ j u) →
      ∫ g, (⨆ v : H l, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
        (∏ j ∈ range l, (Lc (j + 1) * A (j + 1))) *
          ∫ g, (⨆ v : H 0, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by sorry

end FoundationsML.MultiClass
