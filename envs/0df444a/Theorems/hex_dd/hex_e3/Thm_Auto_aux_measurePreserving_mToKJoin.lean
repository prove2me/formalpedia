-- Prove2me | Theorems.hex_dd.hex_e3.Thm_Auto_aux_measurePreserving_mToKJoin
-- name    : Auto.aux_measurePreserving_mToKJoin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:32:21.995617+00:00
-- url     : https://prove2.me/theorems/dde303f6-5b11-568b-bc2f-84b8ed4784bd
-- title:
--   Auto: aux measure Preserving m To KJoin
-- statement:
--   Haar preservation of the coordinate insertion `aux_mToKJoin`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L136-L149
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L136-L149

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_measurePreserving_mToKJoin (d : ℕ) :
    MeasurePreserving (aux_mToKJoin d) volume volume := by sorry
