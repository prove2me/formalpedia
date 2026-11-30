-- Prove2me | Theorems.hex_f6.hex_a0.Thm_Auto_aux_coordinateSum_smul
-- name    : Auto.aux_coordinateSum_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:56.922462+00:00
-- url     : https://prove2.me/theorems/f6a0bff0-fdda-5ad2-88bc-99cadd7a9e79
-- title:
--   Auto: aux coordinate Sum smul
-- statement:
--   Auxiliary algebraic rule for the manuscript's coordinate sum.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L46-L48
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L46-L48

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

theorem Auto.aux_coordinateSum_smul {d : ℕ} (c : ℝ) (x : RealVector d) :
    coordinateSum (c • x) = c * coordinateSum x := by sorry
