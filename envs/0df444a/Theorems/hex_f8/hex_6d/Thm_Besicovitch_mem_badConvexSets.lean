-- Prove2me | Theorems.hex_f8.hex_6d.Thm_Besicovitch_mem_badConvexSets
-- name    : Besicovitch.mem_badConvexSets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:39.582157+00:00
-- url     : https://prove2.me/theorems/f86d8e1c-d362-5a7a-a5e5-f7db564e9160
-- title:
--   Besicovitch: mem bad Convex Sets
-- statement:
--   The Besicovitch construction uses the mem bad Convex Sets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean#L37-L41
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean#L37-L41

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Definitions.hex_f3.hex_d2.Def_Besicovitch_Rectifiability_Selection
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

theorem Besicovitch.mem_badConvexSets {mu : Measure E}
    {F V : Set E} {alpha : ℝ} :
    V ∈ badConvexSets mu F alpha ↔ IsOpen V ∧ Convex ℝ V ∧ (V ∩ F).Nonempty ∧
      ENNReal.ofReal alpha * Metric.ediam V < mu (V \ F) := by sorry
