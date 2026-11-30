-- Prove2me | Theorems.hex_e1.hex_8f.Thm_FoundationsML_ModelSelection_holdout_finite_class_kl_test_set_bound
-- name    : FoundationsML.ModelSelection.holdout_finite_class_kl_test_set_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:29:29.103128+00:00
-- url     : https://prove2.me/theorems/e18fd97d-cdcb-4309-9802-2607cd53bbcc
-- title:
--   Uniform relative-entropy test-set bound over $K$ candidates: $\mathrm{kl}(\widehat R_S(g_j)\|R(g_j))\le\log(K/\delta)/m$
-- statement:
--   A relative-entropy upper confidence bound on the true error that holds simultaneously for finitely many candidates, and hence for any data-dependent choice among them.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $g_0,\dots,g_{K-1}$ hypotheses with measurable disagreement sets and true errors $R(g_j)<1$, fixed independently of the hold-out sample $S\sim D^m$, $m\ge1$. Write $\widehat R_S(g)$ for the empirical error on $S$. Then for every $\delta>0$, with probability at least $1-\delta$, simultaneously for all $j$,
--   $$\widehat R_S(g_j)\le R(g_j)\ \Longrightarrow\ \mathrm{kl}\big(\widehat R_S(g_j)\,\big\|\,R(g_j)\big)\le\frac{\log(K/\delta)}{m},$$
--   where $\mathrm{kl}(q\|p)=q\log\frac qp+(1-q)\log\frac{1-q}{1-p}$.
--
--   Because the bound is uniform, it applies to the candidate chosen by minimizing the validation error, as in the cross-validation procedure of Section 4.4. It is the relative-entropy analogue of the Hoeffding-plus-union-bound guarantee $R(g_j)\le\widehat R_S(g_j)+\sqrt{\log(K/\delta)/(2m)}$, and it yields $R(g_j)\le\log(K/\delta)/m$ for every candidate with zero validation error.
--
--   **Formalization Note.** For $K=0$ the event is the whole sample space. No measurability of the joint event is required; the probability is Lean's outer measure.
-- source:
--   J. Langford, Tutorial on Practical Prediction Theory for Classification, JMLR 6 (2005), Section 3 (test set bound, relative-entropy form) with a union bound over K candidates; Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Uniform relative-entropy test-set bound over `K` fixed candidates evaluated on a hold-out
sample (Langford 2005 + union bound; Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Section 4.4): with probability at least `1 − δ`, for all `j`,
`R̂_S(g_j) ≤ R(g_j) → kl(R̂_S(g_j) ‖ R(g_j)) ≤ log(K/δ)/m`. -/
theorem holdout_finite_class_kl_test_set_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (hR1 : ∀ j, GeneralizationError D c (g j) < 1) (m : ℕ) (hm : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ j : Fin K, EmpiricalError S c (g j) ≤ GeneralizationError D c (g j) →
          EmpiricalError S c (g j) *
              Real.log (EmpiricalError S c (g j) / GeneralizationError D c (g j)) +
            (1 - EmpiricalError S c (g j)) *
              Real.log ((1 - EmpiricalError S c (g j)) / (1 - GeneralizationError D c (g j))) ≤
            Real.log (K / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
