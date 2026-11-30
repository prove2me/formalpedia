-- Prove2me | Theorems.hex_f8.hex_ce.Thm_FoundationsML_ModelSelection_cv_union_bound_weight
-- name    : FoundationsML.ModelSelection.cv_union_bound_weight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:56:07.520944+00:00
-- url     : https://prove2.me/theorems/f8ce8e22-0d0c-4827-acc6-e909a12ac8b6
-- title:
--   CV union-bound weight: $e^{-2n(\varepsilon+\sqrt{\log k/n})^2}\le e^{-2n\varepsilon^2}/k^2$
-- statement:
--   The weighting inequality behind the union bound over candidates in the proof of Theorem 4.4 (cross-validation versus SRM).
--
--   Let $n\ge1$ be the size of the validation sample, $k\ge1$ an index, and $\varepsilon\ge0$. Then
--   $$\exp\!\Big(-2n\Big(\varepsilon+\sqrt{\frac{\log k}{n}}\Big)^{2}\Big)\;\le\;\frac{1}{k^{2}}\,\exp\!\big(-2n\varepsilon^{2}\big).$$
--
--   In the proof of Theorem 4.4, Hoeffding's inequality is applied on the validation sample (of size $n=\alpha m$) to the ERM candidate $h_{S_1,k}$ at accuracy $\varepsilon+\sqrt{\log k/(\alpha m)}$. By this inequality its tail $2e^{-2nt^2}$ is at most $2e^{-2n\varepsilon^2}/k^2$. Summing over $k$ with $\sum_k1/k^2\le2$ bounds the probability that some candidate deviates by $4e^{-2n\varepsilon^2}$, which produces the $\log(4/\delta)$ term of the theorem.
--
--   **Formalization Note.** $\log$ is the natural logarithm `Real.log`; $n,k$ are natural numbers cast to $\mathbb R$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, proof of Theorem 4.4, pp. 69-70 (union bound over k on the validation sample)

import Mathlib

namespace FoundationsML.ModelSelection

/-- The per-index weight in the proof of Theorem 4.4 (cross-validation vs SRM; Mohri,
Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, pp. 69-70): shifting
the deviation by `sqrt(log k / n)` turns the Hoeffding tail `exp(-2 n t²)` into
`exp(-2 n ε²) / k²`. -/
theorem cv_union_bound_weight (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 ≤ ε) :
    Real.exp (-(2 * (n : ℝ) * (ε + Real.sqrt (Real.log k / n)) ^ 2)) ≤
      Real.exp (-(2 * (n : ℝ) * ε ^ 2)) / (k : ℝ) ^ 2 := by sorry

end FoundationsML.ModelSelection
