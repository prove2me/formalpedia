-- Prove2me | Theorems.hex_f4.hex_4e.Thm_Auto_aux_measurePreserving_fourBlockTranspose
-- name    : Auto.aux_measurePreserving_fourBlockTranspose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:58.498543+00:00
-- url     : https://prove2.me/theorems/f44e378c-2c18-5de1-b8b6-8a2022a48cb3
-- title:
--   Auto: aux measure Preserving four Block Transpose
-- statement:
--   Auxiliary Haar preservation of the four-block transpose used only by
--   `aux_measurePreserving_singlyCancellativeA2SourceSquareReorder`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5692-L5736
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5692-L5736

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

theorem Auto.aux_measurePreserving_fourBlockTranspose
    (A B C D : Type*) [MeasureSpace A] [MeasureSpace B]
    [MeasureSpace C] [MeasureSpace D]
    [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
    [SFinite (volume : Measure C)] [SFinite (volume : Measure D)] :
    MeasurePreserving (aux_fourBlockTranspose A B C D) volume volume := by sorry
