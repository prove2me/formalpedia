-- Prove2me | Theorems.hex_e1.hex_1a.Thm_FoundationsML_ModelSelection_rademacher_complexity_nonneg_binary
-- name    : FoundationsML.ModelSelection.rademacher_complexity_nonneg_binary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:05.778358+00:00
-- url     : https://prove2.me/theorems/e11a6508-4955-4f42-ab31-bfb4d6ee7f4c
-- title:
--   Rademacher complexity of a nonempty binary class is nonnegative
-- statement:
--   The Rademacher complexity of a nonempty class of binary classifiers is nonnegative.
--
--   Let $D$ be a distribution on a measurable space $X$, let $m\in\mathbb N$, and let $H$ be a nonempty set of functions $X\to\{-1,+1\}$. Then
--   $$\mathfrak R_m(H)=\mathbb E_{S\sim D^m}\Big[\mathbb E_\sigma\Big[\sup_{h\in H}\frac1m\sum_{i=1}^m\sigma_ih(x_i)\Big]\Big]\ \ge\ 0.$$
--
--   Indeed, already the empirical Rademacher complexity $\widehat{\mathfrak R}_S(H)$ is nonnegative for every sample $S$. The supremum is at least its value at any fixed $h_0\in H$, and that value averages to zero over the Rademacher signs. In the proof of the SRM guarantee (Theorem 4.2), nonnegativity is what allows the term $\mathfrak R_m(H_{k(h)})$ coming from the comparison hypothesis to be absorbed into $2\,\mathfrak R_m(H_{k(h)})$, and it makes the SRM objective bounded below.
--
--   **Formalization Note.** The Rademacher complexity is the platform definition `RademacherComplexity` (Definition 3.2 of the source), the $D^m$-integral of `EmpiricalRademacherComplexity`. When $m=0$ both are $0$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Definitions 3.1-3.2 (pp. 30-31); used in the proof of Theorem 4.2, Section 4.3, p. 67

import Mathlib
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Nonnegativity of the Rademacher complexity of a nonempty `{−1,+1}`-valued class (Mohri,
Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Definition 3.2; used in
the proof of Theorem 4.2, p. 67, to bound `R_m(H_k)` by `2 R_m(H_k)`). -/
theorem rademacher_complexity_nonneg_binary {X : Type*} [MeasurableSpace X] (D : Measure X) (m : ℕ) (H : Set (X → ℝ))
    (hne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) :
    0 ≤ RademacherComplexity D H m := by sorry

end FoundationsML.ModelSelection
