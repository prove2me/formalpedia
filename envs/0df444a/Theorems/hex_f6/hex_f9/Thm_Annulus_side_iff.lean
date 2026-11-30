-- Prove2me | Theorems.hex_f6.hex_f9.Thm_Annulus_side_iff
-- name    : Annulus.side_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:52.557138+00:00
-- url     : https://prove2.me/theorems/f6f911b9-6f57-5dfd-8e94-7379a7705816
-- title:
--   Annulus: side iff
-- statement:
--   The Annulus construction uses the side iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L37-L43
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L37-L43

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*}

theorem Annulus.side_iff (P : ι → Plank) (A : Finset ι) (k : ι) (x : Plane) :
    ((k ∈ A → inner ℝ x (P k).n < (P k).a) ∧ (k ∉ A → (P k).b < inner ℝ x (P k).n)) ↔
      inner ℝ x (outN P A k) < outC P A k := by sorry
