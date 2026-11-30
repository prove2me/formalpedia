-- Prove2me | Theorems.hex_fc.hex_87.Thm_Annulus_measurable_countF
-- name    : Annulus.measurable_countF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:35.148016+00:00
-- url     : https://prove2.me/theorems/fc871d24-f75a-55ae-92d8-fd09209c935b
-- title:
--   Annulus: measurable count F
-- statement:
--   The Annulus construction uses the measurable count F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L298-L300
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L298-L300

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.measurable_countF (P : ι → Plank) : Measurable (fun x => (countF P x : ℝ≥0∞)) := by sorry
