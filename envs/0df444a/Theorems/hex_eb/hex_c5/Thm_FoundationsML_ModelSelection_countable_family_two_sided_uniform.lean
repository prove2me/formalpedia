-- Prove2me | Theorems.hex_eb.hex_c5.Thm_FoundationsML_ModelSelection_countable_family_two_sided_uniform
-- name    : FoundationsML.ModelSelection.countable_family_two_sided_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:07:17.96071+00:00
-- url     : https://prove2.me/theorems/ebc5aa88-4653-43f2-9464-420232690f5a
-- title:
--   Simultaneous Hoeffding bounds for a countable family with $\sqrt{\log k/n}$ penalty
-- statement:
--   Simultaneous two-sided concentration for a countable sequence of fixed hypotheses, with a $\sqrt{\log k}$ penalty.
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $c:X\to\{-1,+1\}$ be a measurable target, and let $(g_k)_{k\ge1}$ be a fixed sequence of measurable $\{-1,+1\}$-valued hypotheses. For a sample $S\sim D^n$ with $n\ge1$ and $\delta\in(0,1)$, the event that
--   $$\big|\widehat R_S(g_k)-R(g_k)\big|\le\sqrt{\frac{\log k}{n}}+\sqrt{\frac{\log(4/\delta)}{2n}}\qquad\text{for every }k\ge1$$
--   is measurable and has probability at least $1-\delta$.
--
--   This is the step of the proof of Theorem 4.4 (cross-validation versus SRM) that controls all candidates simultaneously on the validation sample. Conditionally on the training sample $S_1$, the ERM candidates $g_k=h_{S_1,k}$ are fixed hypotheses, and the validation sample $S_2$ of size $n=\alpha m$ is independent of them. Hoeffding's inequality for each $g_k$ at confidence $\delta/(2k^2)$, combined with $\sum_k1/k^2\le2$, gives the bound. The $\log(4/\delta)$ in the statement of Theorem 4.4 arises this way.
--
--   **Formalization Note.** Errors are expressed through the platform definitions `GeneralizationError` and `EmpiricalError`; $\log$ is the natural logarithm.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, proof of Theorem 4.4, pp. 69-70 (union bound over k on the validation sample)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Validation-sample step of Theorem 4.4 (cross-validation vs SRM; Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, pp. 69-70): for a fixed sequence of
hypotheses `g_k`, with probability at least `1 - δ`, simultaneously for all `k ≥ 1`,
`|R̂_S(g_k) - R(g_k)| ≤ sqrt(log k / n) + sqrt(log(4/δ)/(2n))`. -/
theorem countable_family_two_sided_uniform {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (g : ℕ → (X → ℝ)) (hg : ∀ k, ∀ x, g k x = 1 ∨ g k x = -1) (hg_meas : ∀ k, Measurable (g k))
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    MeasurableSet {S : Fin n → X | ∀ k : ℕ, 1 ≤ k →
        |EmpiricalError S c (g k) - GeneralizationError D c (g k)| ≤
          Real.sqrt (Real.log k / n) + Real.sqrt (Real.log (4 / δ) / (2 * n))} ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin n => D) {S : Fin n → X | ∀ k : ℕ, 1 ≤ k →
        |EmpiricalError S c (g k) - GeneralizationError D c (g k)| ≤
          Real.sqrt (Real.log k / n) + Real.sqrt (Real.log (4 / δ) / (2 * n))}).toReal := by sorry

end FoundationsML.ModelSelection
