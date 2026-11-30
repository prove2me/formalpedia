-- Prove2me | Theorems.hex_ec.hex_e3.Thm_Annulus_measurableSet_extra
-- name    : Annulus.measurableSet_extra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:15:08.326534+00:00
-- url     : https://prove2.me/theorems/ece38475-7a47-5d80-a044-6deb3fcbe6bd
-- title:
--   Annulus: measurable Set extra
-- statement:
--   The Annulus construction uses the measurable Set extra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L242-L244
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L242-L244

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.measurableSet_extra (Q : Plank) (w : ℝ) :
    MeasurableSet (enlarged Q w \ Q.carrier) := by sorry
