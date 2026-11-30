-- Prove2me | Theorems.hex_ff.hex_a8.Thm_Auto_aux_coordinateSum_eraseVector
-- name    : Auto.aux_coordinateSum_eraseVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:34:05.234503+00:00
-- url     : https://prove2.me/theorems/ffa8f25c-0cf0-4242-9ff8-6c303f42aa4c
-- title:
--   Auto: aux coordinate Sum erase Vector
-- statement:
--   The coordinate sum after extracting one coordinate of a real vector.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1516-L1520
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1516-L1520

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

theorem Auto.aux_coordinateSum_eraseVector (d : ℕ) (j : Fin (d + 1))
    (t : RealVector (d + 1)) :
    coordinateSum t = t j + coordinateSum (eraseVector j t) := by sorry
