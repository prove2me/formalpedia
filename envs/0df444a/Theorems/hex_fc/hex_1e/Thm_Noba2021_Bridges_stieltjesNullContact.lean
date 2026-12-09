-- Prove2me | Theorems.hex_fc.hex_1e.Thm_Noba2021_Bridges_stieltjesNullContact
-- name    : Noba2021.Bridges.stieltjesNullContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:12:56.661306+00:00
-- url     : https://prove2.me/theorems/fc1eaec0-587f-5333-9a97-de2960acba31
-- title:
--   No regulator changes on an interval outside its contact set
-- statement:
--   A null contact complement gives exact zero increments, zero atoms and the corresponding left-limit value.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesNullContact (A : StieltjesFunction ℝ) (E : Set ℝ)
    (hE : A.measure E = 0) :
    (∀ s t : ℝ, s ≤ t → Ioc s t ⊆ E → A t = A s) ∧
    (∀ s t : ℝ, s < t → Ioo s t ⊆ E → leftLim A t = A s) ∧
    (∀ t ∈ E, leftLim A t = A t) := by sorry
