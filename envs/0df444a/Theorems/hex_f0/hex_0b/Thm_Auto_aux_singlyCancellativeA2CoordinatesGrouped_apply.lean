-- Prove2me | Theorems.hex_f0.hex_0b.Thm_Auto_aux_singlyCancellativeA2CoordinatesGrouped_apply
-- name    : Auto.aux_singlyCancellativeA2CoordinatesGrouped_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:53.299298+00:00
-- url     : https://prove2.me/theorems/f00bf1ee-f31e-4a3c-a7d4-f2b84a63ef0b
-- title:
--   Auto: aux singly Cancellative A2 Coordinates Grouped apply
-- statement:
--   The literal coordinate formula for the grouped A² change of variables.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5054-L5057
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5054-L5057

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_singlyCancellativeA2CoordinatesGrouped_apply (k d : ℕ)
    (y0 y1 : RealVector k) (r0 r1 t : ℝ) (x : RealVector (d + 1)) :
    aux_singlyCancellativeA2CoordinatesGrouped k d ((((y0, r0), (y1, r1)), x), t) =
      (((Fin.lastCases r0 y0, Fin.lastCases r1 y1), r0 - t), x) := by sorry
