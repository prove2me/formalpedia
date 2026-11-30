-- Prove2me | Theorems.hex_df.hex_9b.Thm_FoundationsML_MultiClass_lee_lin_wahba_msvm_hinge_calibrated
-- name    : FoundationsML.MultiClass.lee_lin_wahba_msvm_hinge_calibrated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:20:57.564383+00:00
-- url     : https://prove2.me/theorems/df9b5ce7-6bb5-413a-9745-45c63700f87e
-- title:
--   Lee–Lin–Wahba multi-class SVM (sum-to-zero hinge) is calibrated: $W^\ast=K(1-q_{\max})$ and gap $\ge q_{\max}-q_t$
-- statement:
--   This concerns the multi-category SVM of Lee, Lin and Wahba (2004) in the form analysed by Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.2): the *constrained comparison method*, Eq. (12), with the hinge loss $\varphi(v)=(1-v)_+$. Zhang's Theorem 8 shows that this method is infinite-sample consistent, by a compactness argument. This theorem gives the conditional minimizer, the minimum value and an explicit calibration gap.
--
--   **Setting.** Let $K\ge2$ and let $q\in\Lambda_K$ be a vector of conditional class probabilities: $q_c\ge0$ and $\sum_cq_c=1$. Scores $f\in\mathbb R^K$ are constrained by $\sum_kf_k=0$. For an example of class $c$ the loss is $\sum_{k\ne c}(1+f_k)_+$, so the conditional risk is
--   $$
--   W(q,f)=\sum_{c}q_c\sum_{k\ne c}(1+f_k)_+ .
--   $$
--
--   **Statement.**
--
--   1. (Zhang's Eq. (13).) $W(q,f)=\sum_k(1-q_k)(1+f_k)_+$.
--   2. Let $m$ be a most likely class, i.e. $q_k\le q_m$ for all $k$. Then:
--      - every $f$ with $\sum_kf_k=0$ satisfies $W(q,f)\ge K(1-q_m)$;
--      - the scores $f_m=K-1$, $f_k=-1$ for $k\ne m$, satisfy the constraint and attain $W=K(1-q_m)$;
--      - (calibration) if $\sum_kf_k=0$ and $t$ is a predicted label, $f_t=\max_kf_k$, then
--   $$W(q,f)\ \ge\ K(1-q_m)+(q_m-q_t).$$
--
--   So any score vector that predicts a label $t$ whose probability falls short of the maximum by $\gamma=q_m-q_t>0$ pays at least $\gamma$ above the minimal conditional risk. This is the strict inequality $\inf\{W(q,f):f\in\Omega,\ f_t=\sup_kf_k\}>W^\ast(q)$ that Zhang's Theorem 8 establishes, with an explicit linear gap. The minimizer is the Bayes rule encoded as $f_m=K-1$, as found by Lee, Lin and Wahba.
--
--   **Formalization Note.** The sum over $k\ne c$ is written over all $k$, with the term $k=c$ set to $0$. Labels are `Fin K`.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.2: Eq. (12) (constrained comparison method, motivated by Lee, Lin, Wahba 2004), Eq. (13), Theorem 8 (ISC; the SVM hinge loss phi(z)=(1-z)_+ is included)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem lee_lin_wahba_msvm_hinge_calibrated {K : ℕ} (hK : 2 ≤ K) (q : Fin K → ℝ) (hq0 : ∀ c, 0 ≤ q c)
    (hq1 : ∑ c, q c = 1) :
    let W : (Fin K → ℝ) → ℝ := fun f =>
      ∑ c, q c * ∑ k, (if k = c then 0 else max 0 (1 + f k))
    (∀ f : Fin K → ℝ, W f = ∑ k, (1 - q k) * max 0 (1 + f k)) ∧
    (∀ m : Fin K, (∀ k, q k ≤ q m) →
      (∀ f : Fin K → ℝ, ∑ k, f k = 0 → (K : ℝ) * (1 - q m) ≤ W f) ∧
      W (fun k => if k = m then (K : ℝ) - 1 else -1) = (K : ℝ) * (1 - q m) ∧
      ∀ t : Fin K, ∀ f : Fin K → ℝ, ∑ k, f k = 0 → (∀ k, f k ≤ f t) →
        (K : ℝ) * (1 - q m) + (q m - q t) ≤ W f) := by sorry

end FoundationsML.MultiClass
