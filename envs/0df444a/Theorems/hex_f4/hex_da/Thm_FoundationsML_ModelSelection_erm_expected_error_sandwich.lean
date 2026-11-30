-- Prove2me | Theorems.hex_f4.hex_da.Thm_FoundationsML_ModelSelection_erm_expected_error_sandwich
-- name    : FoundationsML.ModelSelection.erm_expected_error_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:36:30.777831+00:00
-- url     : https://prove2.me/theorems/f4da79f6-cf4b-4b91-93b9-d09b838778c8
-- title:
--   $\mathbb E[\widehat R_S(h^{ERM}_S)]\le\inf_{h\in H}R(h)\le\mathbb E[R(h^{ERM}_S)]$ (Exercise 4.1)
-- statement:
--   Expected empirical and true errors of ERM sandwich the best-in-class error (Exercise 4.1).
--
--   Let $D$ be a probability distribution on a measurable space $X$, $c:X\to Y$ a target concept, and $H$ a nonempty hypothesis set. For a sample $S\in X^m$ let $h_S^{ERM}\in H$ minimize the empirical error $\widehat R_S(h)=\frac1m\sum_{i=1}^m1_{h(x_i)\ne c(x_i)}$ over $H$, and let $R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$. Assume that each disagreement set $\{h\ne c\}$, $h\in H$, is measurable, and that $S\mapsto R(h_S^{ERM})$ is measurable. Then
--   $$\mathbb E_{S\sim D^m}\big[\widehat R_S(h_S^{ERM})\big]\;\le\;\inf_{h\in H}R(h)\;\le\;\mathbb E_{S\sim D^m}\big[R(h_S^{ERM})\big]. \tag{4.13}$$
--
--   The empirical error of the ERM solution is optimistically biased, and its true error is pessimistically biased, relative to the best error achievable in $H$.
--
--   **Formalization Note.** Expectations are Bochner integrals over $D^m$ (`Measure.pi`). The left inequality needs no measurability of $S\mapsto\widehat R_S(h_S^{ERM})$: if that map is not integrable, its Bochner integral is $0$. The right inequality uses the measurability of $S\mapsto R(h_S^{ERM})$, which the book's standing measurability conventions provide.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.9, Exercise 4.1, Eq. (4.13), p. 78

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Exercise 4.1 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 78): for empirical risk minimization over `H`,
`E_S[R̂_S(h_S^ERM)] ≤ inf_{h ∈ H} R(h) ≤ E_S[R(h_S^ERM)]`. -/
theorem erm_expected_error_sandwich {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (H : Set (X → Y)) (hH : H.Nonempty) (m : ℕ)
    (hERM : (Fin m → X) → (X → Y))
    (hERM_mem : ∀ S, hERM S ∈ H)
    (hERM_min : ∀ S, ∀ h ∈ H, EmpiricalError S c (hERM S) ≤ EmpiricalError S c h)
    (hH_meas : ∀ h ∈ H, MeasurableSet {x | h x ≠ c x})
    (hR_meas : Measurable (fun S : Fin m → X => GeneralizationError D c (hERM S))) :
    ∫ S, EmpiricalError S c (hERM S) ∂(Measure.pi (fun _ : Fin m => D)) ≤
        sInf (GeneralizationError D c '' H) ∧
      sInf (GeneralizationError D c '' H) ≤
        ∫ S, GeneralizationError D c (hERM S) ∂(Measure.pi (fun _ : Fin m => D)) := by sorry

end FoundationsML.ModelSelection
