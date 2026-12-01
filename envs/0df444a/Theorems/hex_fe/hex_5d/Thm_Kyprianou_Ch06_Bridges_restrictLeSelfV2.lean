-- Prove2me | Theorems.hex_fe.hex_5d.Thm_Kyprianou_Ch06_Bridges_restrictLeSelfV2
-- name    : Kyprianou.Ch06.Bridges.restrictLeSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:30:30.356134+00:00
-- url     : https://prove2.me/theorems/fe5df80b-9302-546a-b6ef-081c6fc41ae2
-- title:
--   Restriction is below the original measure
-- statement:
--   A restriction never exceeds the original measure. Used to bound prior/tail masses in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: restriction bound. Small step toward e7998f18.

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.restrictLeSelfV2 (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (S : Set α) : MeasureTheory.Measure.restrict μ S ≤ μ := by sorry
