-- Prove2me | Theorems.hex_fb.hex_cd.Thm_Auto_aux_measurePreserving_singlyCancellativeA2GroupedReorder
-- name    : Auto.aux_measurePreserving_singlyCancellativeA2GroupedReorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:22:11.254856+00:00
-- url     : https://prove2.me/theorems/fbcdd423-1f92-54e6-9164-7ca7d25fcb09
-- title:
--   Auto: aux measure Preserving singly Cancellative A2 Grouped Reorder
-- statement:
--   Haar preservation of the A² Fubini reassociation.  This is used immediately
--   in `aux_measurePreserving_singlyCancellativeA2CoordinatesGrouped`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5102-L5127
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5102-L5127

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

theorem Auto.aux_measurePreserving_singlyCancellativeA2GroupedReorder (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeA2GroupedReorder k d) volume volume := by sorry
