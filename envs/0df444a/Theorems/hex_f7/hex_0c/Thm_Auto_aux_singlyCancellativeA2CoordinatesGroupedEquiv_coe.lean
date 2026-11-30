-- Prove2me | Theorems.hex_f7.hex_0c.Thm_Auto_aux_singlyCancellativeA2CoordinatesGroupedEquiv_coe
-- name    : Auto.aux_singlyCancellativeA2CoordinatesGroupedEquiv_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:34:50.166051+00:00
-- url     : https://prove2.me/theorems/f70cc6fb-69a0-5db2-9029-683dfcf579a2
-- title:
--   Auto: aux singly Cancellative A2 Coordinates Grouped Equiv coe
-- statement:
--   The measurable-equivalence coercion is the literal grouped A² map.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5231-L5239
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5231-L5239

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

theorem Auto.aux_singlyCancellativeA2CoordinatesGroupedEquiv_coe (k d : ℕ) :
    (aux_singlyCancellativeA2CoordinatesGroupedEquiv k d :
      aux_singlyCancellativeA2GroupedSource k d → aux_singlyCancellativeA2Target k d) =
      aux_singlyCancellativeA2CoordinatesGrouped k d := by sorry
