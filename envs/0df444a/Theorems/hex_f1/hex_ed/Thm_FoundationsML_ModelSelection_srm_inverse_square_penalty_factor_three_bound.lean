-- Prove2me | Theorems.hex_f1.hex_ed.Thm_FoundationsML_ModelSelection_srm_inverse_square_penalty_factor_three_bound
-- name    : FoundationsML.ModelSelection.srm_inverse_square_penalty_factor_three_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:46:20.753166+00:00
-- url     : https://prove2.me/theorems/f1ed8e89-98cd-562d-9314-ecb0ae08d890
-- title:
--   SRM with $\log k$ penalty, high probability: $R(h_{\hat k})\le3R(h_k)+\frac6m\log\frac{\pi^2k^2}{3\delta}$
-- statement:
--   A high-probability fast-rate guarantee for structural risk minimization over a sequence of candidates, with a penalty of order $\log k/m$ that does not depend on the confidence level.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $h_1,h_2,\dots$ hypotheses with measurable disagreement sets. For samples $S\sim D^m$, $m\ge1$, let $\hat k(S)\ge1$ minimize the penalized empirical error:
--   $$\widehat R_S(h_{\hat k})+\frac1m\log\frac{\pi^2\hat k^2}{6}\le\widehat R_S(h_k)+\frac1m\log\frac{\pi^2k^2}{6}\quad\text{for all }k\ge1 .$$
--   Then for every $\delta>0$, with probability at least $1-\delta$, simultaneously for all $k\ge1$,
--   $$R(h_{\hat k})\le3\,R(h_k)+\frac6m\log\frac{\pi^2k^2}{3\delta}.$$
--
--   This is the fast-rate counterpart of the SRM learning guarantee (Theorem 4.2) for a sequence of candidates. It uses the same weights $\frac6{\pi^2k^2}$ in the union bound, logarithmic rather than square-root deviation terms, and the multiplicative constant $3$. It is the instance $w_k=6/(\pi^2k^2)$ of the prior-weighted bound `srm_prior_weighted_factor_three_oracle`.
--
--   **Formalization Note.** The selection rule need not be measurable; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (structural risk minimization), SRM objective eq. (4.4) and the inverse-square weighted union bound in the proof of Theorem 4.2, pp. 65-67; exponential-moment bounds of Appendix D

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- High-probability fast-rate guarantee for penalized selection over a sequence `h_1, h_2, …` with the
inverse-square weights of Theorem 4.2 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Section 4.3, SRM objective (4.4) and the proof of Theorem 4.2, pp. 65-67):
if `sel` minimizes `R̂_S(h_k) + log(π² k² / 6)/m` over `k ≥ 1`, then with probability at least
`1 − δ`, `R(h_sel) ≤ 3 R(h_k) + 6 log(π² k² / (3δ))/m` for all `k ≥ 1`. -/
theorem srm_inverse_square_penalty_factor_three_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ k, MeasurableSet {x | h k x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → ℕ) (hsel1 : ∀ S, 1 ≤ sel S)
    (hopt : ∀ S k, 1 ≤ k →
      EmpiricalError S c (h (sel S)) + Real.log (Real.pi ^ 2 * (sel S : ℝ) ^ 2 / 6) / m ≤
        EmpiricalError S c (h k) + Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / m)
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ k : ℕ, 1 ≤ k → GeneralizationError D c (h (sel S)) ≤
          3 * GeneralizationError D c (h k) +
            6 * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / (3 * δ)) / m}).toReal := by sorry

end FoundationsML.ModelSelection
