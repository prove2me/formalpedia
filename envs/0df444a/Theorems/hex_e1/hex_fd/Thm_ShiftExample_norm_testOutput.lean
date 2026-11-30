-- Prove2me | Theorems.hex_e1.hex_fd.Thm_ShiftExample_norm_testOutput
-- name    : ShiftExample.norm_testOutput
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:29.454904+00:00
-- url     : https://prove2.me/theorems/e1fdf1ae-8aae-4bf8-b636-bcbd078c1a79
-- title:
--   Shift Example: norm test Output
-- statement:
--   The Shift Example construction uses the norm test Output property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L487-L490
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L487-L490

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_96.hex_0d.Def_ALCS_Examples_FinitePNotZeroClass
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open ShiftExample
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {φ : ℝ → ℝ} {A : Set ℝ}

theorem ShiftExample.norm_testOutput (hp : p ≠ ∞) {t : ℝ} (ht : 0 ≤ t) :
    ‖testOutput p t‖ = t ^ (1 / p.toReal) := by sorry
