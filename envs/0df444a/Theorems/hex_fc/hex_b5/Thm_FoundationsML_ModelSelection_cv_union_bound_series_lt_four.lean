-- Prove2me | Theorems.hex_fc.hex_b5.Thm_FoundationsML_ModelSelection_cv_union_bound_series_lt_four
-- name    : FoundationsML.ModelSelection.cv_union_bound_series_lt_four
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:31:50.682101+00:00
-- url     : https://prove2.me/theorems/fcb52c21-2ace-51ef-b563-163858217c72
-- title:
--   $\sum_{k\ge1}2e^{-2n(\epsilon+\sqrt{\log k/n})^2}\le\frac{\pi^2}3e^{-2n\epsilon^2}<4e^{-2n\epsilon^2}$
-- statement:
--   The union-bound series in the proof of Proposition 4.3.
--
--   Let $n\ge1$ (the size $\alpha m$ of the validation sample) and $\epsilon\ge0$. Then
--   $$\sum_{k=1}^{\infty}2\exp\!\Big(-2n\Big[\epsilon+\sqrt{\tfrac{\log k}{n}}\Big]^2\Big)\le\frac{\pi^2}{3}\,e^{-2n\epsilon^2}<4\,e^{-2n\epsilon^2}.$$
--
--   In the proof of Proposition 4.3, conditionally on $S_1$, the union bound over the countably many candidates $h^{ERM}_{S_1,k}$, together with Hoeffding's inequality for each, bounds the probability that some $k$ violates $|R(h^{ERM}_{S_1,k})-\widehat R_{S_2}(h^{ERM}_{S_1,k})|\le\epsilon+\sqrt{\log k/(\alpha m)}$ by this series. Each term is at most $2e^{-2n\epsilon^2}/k^2$, and $\sum_k1/k^2=\pi^2/6$. The constant $4$ in Proposition 4.3 comes from $\pi^2/3<4$.
--
--   **Formalization Note.** The series is indexed by $k\in\mathbb N$ with the class index $k+1$, so it runs over all classes $k+1\ge1$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, proof of Proposition 4.3, p. 69 (final display '... <= pi^2/3 e^{-2 alpha m eps^2} < 4 e^{-2 alpha m eps^2}')

import Mathlib

open Real

namespace FoundationsML.ModelSelection

/-- The summation step in the proof of Proposition 4.3 (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 69): with `n = αm` validation points and
`ε ≥ 0`, summing the per-class Hoeffding weights over all classes `k ≥ 1` gives
`Σ_{k≥1} 2 e^{−2n(ε + √(log k / n))²} ≤ (π²/3) e^{−2nε²} < 4 e^{−2nε²}`. -/
theorem cv_union_bound_series_lt_four (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 ≤ ε) :
    ∑' k : ℕ, 2 * Real.exp (-(2 * (n : ℝ) * (ε + Real.sqrt (Real.log ((k : ℝ) + 1) / n)) ^ 2)) ≤
        π ^ 2 / 3 * Real.exp (-(2 * (n : ℝ) * ε ^ 2)) ∧
      π ^ 2 / 3 * Real.exp (-(2 * (n : ℝ) * ε ^ 2)) < 4 * Real.exp (-(2 * (n : ℝ) * ε ^ 2)) := by sorry

end FoundationsML.ModelSelection
