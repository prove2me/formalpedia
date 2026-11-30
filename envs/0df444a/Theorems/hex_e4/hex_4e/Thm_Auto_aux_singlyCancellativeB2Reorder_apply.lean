-- Prove2me | Theorems.hex_e4.hex_4e.Thm_Auto_aux_singlyCancellativeB2Reorder_apply
-- name    : Auto.aux_singlyCancellativeB2Reorder_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:14.730178+00:00
-- url     : https://prove2.me/theorems/e44e7504-cea5-5216-8da9-27ec33bc4767
-- title:
--   Auto: aux singly Cancellative B2 Reorder apply
-- statement:
--   The literal formula for the B² Fubini reordering.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4322-L4324
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4322-L4324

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

theorem Auto.aux_singlyCancellativeB2Reorder_apply (k d : ℕ)
    (y : RealVector k × RealVector k) (t : ℝ) (x : RealVector d) :
    aux_singlyCancellativeB2Reorder k d (y, (t, x)) = ((y, x), t) := by sorry
