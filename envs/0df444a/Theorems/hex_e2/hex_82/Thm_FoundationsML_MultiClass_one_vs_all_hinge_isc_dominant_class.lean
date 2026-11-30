-- Prove2me | Theorems.hex_e2.hex_82.Thm_FoundationsML_MultiClass_one_vs_all_hinge_isc_dominant_class
-- name    : FoundationsML.MultiClass.one_vs_all_hinge_isc_dominant_class
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:49:57.07365+00:00
-- url     : https://prove2.me/theorems/e2828a50-f112-5237-a412-ff50f94dbc21
-- title:
--   SVM one-vs-all is consistent iff-type: gap $4q_j-2$ when $q_j>\frac12$, failure at $q=(\frac25,\frac3{10},\frac3{10})$ (Zhang, Section 4.3)
-- statement:
--   This formalizes the remark in Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3, p. 1236, after Theorem 9) on the SVM one-vs-all method. It is not consistent in general, but it is consistent at every distribution whose dominant class has conditional probability larger than $\frac12$.
--
--   **Setting.** The one-vs-all method (14) with the hinge loss $\varphi(z)=(1-z)_+$ has conditional risk
--   $$
--   W(q,f)=\sum_{c=1}^K\big[q_c(1-f_c)_++(1-q_c)(1+f_c)_+\big],\qquad f\in\mathbb R^K,
--   $$
--   for class probabilities $q\in\Lambda_K$ ($q_c\ge0$, $\sum_cq_c=1$).
--
--   **Statement.**
--
--   1. *(Dominant class.)* Let $q_j>\frac12$ and $q_i<q_j$. For every $f$ with $f_i=\max_kf_k$ there is $g$ with
--   $$
--   W(q,g)+(4q_j-2)\le W(q,f).
--   $$
--   So $\inf\{W(q,f):f_i=\max_kf_k\}\ge W^\ast(q)+(4q_j-2)>W^\ast(q)$, and the method is infinite-sample consistent at such $q$, with an explicit gap.
--   2. *(Failure without a dominant class.)* For $K=3$ and $q=(\frac25,\frac3{10},\frac3{10})$, the score $f=(-1,-1,-1)$ minimizes $W(q,\cdot)$ globally. Yet $f_2=\max_kf_k$ although $q_2<q_1$. So consistency fails at this $q$.
--
--   This illustrates the remark that the hinge loss is excluded from Theorem 10, but SVM one-vs-all may still perform well when the true label is predictable with probability above one half.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, p. 1236, remark after Theorem 9 (SVM one-versus-all consistent when the dominant class has conditional probability > 0.5; Theorem 10 excludes the hinge loss)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem one_vs_all_hinge_isc_dominant_class :
    (∀ (K : ℕ) (q : Fin K → ℝ), (∀ c, 0 ≤ q c) → ∑ c, q c = 1 →
      ∀ i j : Fin K, 1 / 2 < q j → q i < q j →
      ∀ f : Fin K → ℝ, (∀ k, f k ≤ f i) → ∃ g : Fin K → ℝ,
        ∑ c, (q c * max (1 - g c) 0 + (1 - q c) * max (1 + g c) 0) + (4 * q j - 2) ≤
          ∑ c, (q c * max (1 - f c) 0 + (1 - q c) * max (1 + f c) 0)) ∧
    (∃ q : Fin 3 → ℝ, (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1 ∧ q 1 < q 0 ∧
      ∃ f : Fin 3 → ℝ, (∀ k, f k ≤ f 1) ∧ ∀ g : Fin 3 → ℝ,
        ∑ c, (q c * max (1 - f c) 0 + (1 - q c) * max (1 + f c) 0) ≤
          ∑ c, (q c * max (1 - g c) 0 + (1 - q c) * max (1 + g c) 0)) := by sorry

end FoundationsML.MultiClass
