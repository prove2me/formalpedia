-- Prove2me | Theorems.hex_f7.hex_b0.Thm_Auto_aux_prismCoordinateReorderEquiv_apply
-- name    : Auto.aux_prismCoordinateReorderEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:55.096299+00:00
-- url     : https://prove2.me/theorems/f7b08818-551f-490f-9e76-5e5cf0afebea
-- title:
--   Auto: aux prism Coordinate Reorder Equiv apply
-- statement:
--   Literal formula for the global prism block reordering.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1423-L1425
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1423-L1425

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

theorem Auto.aux_prismCoordinateReorderEquiv_apply (k d : ℕ) (u a : RealVector k)
    (s : ℝ) (t : RealVector d) :
    aux_prismCoordinateReorderEquiv k d (u, (s, (a, t))) = ((a, u), (s, t)) := by sorry
