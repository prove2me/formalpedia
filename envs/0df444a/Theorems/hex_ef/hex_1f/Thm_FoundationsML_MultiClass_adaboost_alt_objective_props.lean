-- Prove2me | Theorems.hex_ef.hex_1f.Thm_FoundationsML_MultiClass_adaboost_alt_objective_props
-- name    : FoundationsML.MultiClass.adaboost_alt_objective_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:00:36.099861+00:00
-- url     : https://prove2.me/theorems/ef1f0f8e-6e92-549e-b5e6-c20d69a1580d
-- title:
--   Alternative multi-class boosting objective (9.25): convex, $G\le F/k$, upper bound on the average-margin error
-- statement:
--   This formalizes the properties of the alternative multi-class boosting objective of Exercise 9.3.
--
--   Let $\mathcal X$ be an input space, $k\ge 1$ the number of classes, and $S=((x_1,y_1),\dots,(x_m,y_m))$ a multi-label sample, where each label $y_i\in\{-1,+1\}^k$ has coordinates $y_i[l]$. Let $h_1,\dots,h_N:\mathcal X\times[k]\to\mathbb R$ be base hypotheses, and for $\alpha\in\mathbb R^N$ put $f(x,l)=\sum_{t=1}^N\alpha_t h_t(x,l)$. The alternative objective (9.25) is
--
--   $$
--   G(\alpha)=\sum_{i=1}^m \exp\Big(-\frac1k\sum_{l=1}^k y_i[l]\,f(x_i,l)\Big),
--   $$
--
--   and the AdaBoost.MH objective (9.13) is $F(\alpha)=\sum_{i=1}^m\sum_{l=1}^k \exp\big(-y_i[l]\,f(x_i,l)\big)$. Then:
--
--   1. $G$ is convex on $\mathbb R^N$;
--   2. for every $\alpha$, $G(\alpha)\le \frac1k F(\alpha)$;
--   3. for every $\alpha$, $G$ upper-bounds the number of training points with non-positive average margin:
--   $$
--   \sum_{i=1}^m \mathbf 1\Big[\sum_{l=1}^k y_i[l]\,f(x_i,l)\le 0\Big]\le G(\alpha).
--   $$
--
--   The comparison with $F$ is the one the exercise asks for via convexity of the exponential, and item 3 makes precise which multi-label error $G$ upper-bounds: the error that counts a point as misclassified when its label-averaged margin $\frac1k\sum_l y_i[l]f(x_i,l)$ is non-positive.
--
--   **Formalization Note** Labels are encoded as Booleans, with $y_i[l]=+1$ for `true` and $-1$ for `false`; base hypotheses are real-valued functions on $\mathcal X\times\mathrm{Fin}\,k$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Chapter 9, Exercise 9.3, objective (9.25), p. 237; AdaBoost.MH objective (9.13), p. 222

import Mathlib

namespace FoundationsML.MultiClass

theorem adaboost_alt_objective_props {X : Type*} (k m N : ℕ) (hk : 1 ≤ k) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ) :
    ConvexOn ℝ Set.univ (fun α : Fin N → ℝ => ∑ i,
      Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) *
        ∑ j, α j * h j (S i, l)))) ∧
    (∀ α : Fin N → ℝ, ∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) *
        ∑ j, α j * h j (S i, l))) ≤
      (1 / (k : ℝ)) * ∑ i, ∑ l,
        Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) ∧
    (∀ α : Fin N → ℝ, (∑ i, (if ∑ l, (if y i l then (1 : ℝ) else -1) *
        ∑ j, α j * h j (S i, l) ≤ 0 then (1 : ℝ) else 0)) ≤
      ∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) *
        ∑ j, α j * h j (S i, l)))) := by sorry

end FoundationsML.MultiClass
