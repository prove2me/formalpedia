-- Prove2me | Theorems.hex_fd.hex_da.Thm_Auto_aux_measurePreserving_eraseCoordinateSplit
-- name    : Auto.aux_measurePreserving_eraseCoordinateSplit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:53.3906+00:00
-- url     : https://prove2.me/theorems/fddac35d-fb79-57b7-901f-3a2f1cda14a4
-- title:
--   Auto: aux measure Preserving erase Coordinate Split
-- statement:
--   The coordinate splitting `aux_eraseCoordinateSplit` is Haar preserving.  This
--   is the coordinate-permutation step used to isolate the distinguished cube
--   coordinate in the positivity and monotonicity arguments.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9207-L9221
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9207-L9221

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

theorem Auto.aux_measurePreserving_eraseCoordinateSplit (k : ℕ) (i : Fin (k + 1)) :
    MeasurePreserving (aux_eraseCoordinateSplit k i) volume volume := by sorry
