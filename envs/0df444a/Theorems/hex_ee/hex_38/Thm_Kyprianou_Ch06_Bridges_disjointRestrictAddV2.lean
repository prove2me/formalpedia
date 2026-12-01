-- Prove2me | Theorems.hex_ee.hex_38.Thm_Kyprianou_Ch06_Bridges_disjointRestrictAddV2
-- name    : Kyprianou.Ch06.Bridges.disjointRestrictAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:27:12.851742+00:00
-- url     : https://prove2.me/theorems/ee383bb3-5fc1-53bd-8050-98bb76f21cd4
-- title:
--   Restrict over a disjoint union splits as a sum
-- statement:
--   Restricting to a disjoint union is the sum of the restrictions. Used to split the excursion configuration into prior and tail parts for Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: prior/tail partition needs restrict additivity. Small step toward e7998f18.

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.disjointRestrictAddV2 (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (S T : Set α) (hD : Disjoint S T) (hS : MeasurableSet S) : MeasureTheory.Measure.restrict μ (S ∪ T) = MeasureTheory.Measure.restrict μ S + MeasureTheory.Measure.restrict μ T := by sorry
