-- Prove2me | Theorems.hex_e5.hex_31.Thm_Auto_aux_measurePreserving_prismInnerReorder
-- name    : Auto.aux_measurePreserving_prismInnerReorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:09.634484+00:00
-- url     : https://prove2.me/theorems/e531d7e3-70d2-4650-94c9-be31a347fd30
-- title:
--   Auto: aux measure Preserving prism Inner Reorder
-- statement:
--   Haar preservation of the inner four-block coordinate reordering.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1364-L1407
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1364-L1407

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

theorem Auto.aux_measurePreserving_prismInnerReorder (k d : ℕ) :
    MeasurePreserving (aux_prismInnerReorderEquiv k d) volume volume := by sorry
