-- Prove2me | Theorems.hex_fd.hex_ea.Thm_Auto_aux_coordinateSum_oldPrismTail
-- name    : Auto.aux_coordinateSum_oldPrismTail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:23:12.894024+00:00
-- url     : https://prove2.me/theorems/fdea219c-ddfc-5e4c-a72b-b711125f600a
-- title:
--   Auto: aux coordinate Sum old Prism Tail
-- statement:
--   Auxiliary coordinate-sum transport along the old prism-tail equivalence.  It
--   is used by `aux_singlyCancellativeA2_sourceIntegrand_eq_weightedAProduct`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5863-L5872
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5863-L5872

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

theorem Auto.aux_coordinateSum_oldPrismTail (k d : ℕ) (x : RealVector (d + 1)) :
    coordinateSum (aux_oldPrismTail k d x) = coordinateSum x := by sorry
