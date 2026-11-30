-- Prove2me | Theorems.hex_e6.hex_e1.Thm_FoundationsML_ModelSelection_srm_prior_weighted_one_plus_eps_oracle
-- name    : FoundationsML.ModelSelection.srm_prior_weighted_one_plus_eps_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:18.835294+00:00
-- url     : https://prove2.me/theorems/e6e1592a-74f9-5fd3-9c92-9aabb9ee8cdf
-- title:
--   Prior-weighted SRM with constant $(1+\varepsilon)^2$: $R(h_{\hat\imath})\le(1+\varepsilon)^2R(h_i)+O\big(\frac{\log(1/(w_i\delta))}{\varepsilon m}\big)$
-- statement:
--   Structural risk minimization with a prior over a countable family of hypotheses, with a fast-rate oracle inequality whose multiplicative constant can be made arbitrarily close to $1$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $h_0,h_1,\dots$ hypotheses with measurable disagreement sets. Let $w_i\ge0$ be summable weights with $\sum_iw_i\le1$. Fix $0<\varepsilon\le1$ and, for samples $S\sim D^m$ with $m\ge1$, let $\hat\imath(S)$ satisfy $w_{\hat\imath}>0$ and
--   $$\widehat R_S(h_{\hat\imath})+\frac{1+\varepsilon}{2\varepsilon m}\log\frac1{w_{\hat\imath}}\le\widehat R_S(h_i)+\frac{1+\varepsilon}{2\varepsilon m}\log\frac1{w_i}\quad\text{for all }i\text{ with }w_i>0 .$$
--   Then for every $\delta>0$, with probability at least $1-\delta$, simultaneously for all $i$ with $w_i>0$,
--   $$R(h_{\hat\imath})\le(1+\varepsilon)^2R(h_i)+\frac{(1+\varepsilon)(3+\varepsilon)}{2\varepsilon m}\log\frac{2}{w_i\delta}.$$
--
--   The penalty plays the role of the complexity term in the SRM objective (4.4). Its scale $\frac{1+\varepsilon}{2\varepsilon}$ is matched to the desired multiplicative constant $(1+\varepsilon)^2$. For $\varepsilon=1$ this is the penalty $\frac1m\log\frac1{w_i}$ of `srm_prior_weighted_factor_three_oracle`, but with constant $4$ instead of $3$. As $\varepsilon\to0$ the constant approaches $1$ at the price of larger penalties.
--
--   **Formalization Note.** Summability of $w$ is assumed explicitly. The selection rule need not be measurable; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (structural risk minimization), SRM objective eq. (4.4) and the weighted union bound in the proof of Theorem 4.2, pp. 65-67; exponential-moment (Chernoff) bounds of Appendix D

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Near-optimal-constant fast-rate oracle inequality for SRM over a countable family with prior
weights `w` (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
Section 4.3, SRM objective (4.4) and the weighted union bound of Theorem 4.2, pp. 65-67): for
`0 < ε ≤ 1`, if `h_sel` minimizes `R̂_S(h_i) + (1+ε) log(1/w_i)/(2ε m)`, then with probability at least
`1 − δ`, `R(h_sel) ≤ (1+ε)² R(h_i) + (1+ε)(3+ε) log(2/(w_i δ))/(2ε m)` for all `i` with `w_i > 0`. -/
theorem srm_prior_weighted_one_plus_eps_oracle {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ i, MeasurableSet {x | h i x ≠ c x})
    (w : ℕ → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hws : Summable w) (hw1 : ∑' i, w i ≤ 1)
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (sel : (Fin m → X) → ℕ) (hsel0 : ∀ S, 0 < w (sel S))
    (hopt : ∀ S i, 0 < w i →
      EmpiricalError S c (h (sel S)) + (1 + ε) * Real.log (1 / w (sel S)) / (2 * ε * m) ≤
        EmpiricalError S c (h i) + (1 + ε) * Real.log (1 / w i) / (2 * ε * m))
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ i, 0 < w i → GeneralizationError D c (h (sel S)) ≤
          (1 + ε) ^ 2 * GeneralizationError D c (h i) +
            (1 + ε) * (3 + ε) * Real.log (2 / (w i * δ)) / (2 * ε * m)}).toReal := by sorry

end FoundationsML.ModelSelection
