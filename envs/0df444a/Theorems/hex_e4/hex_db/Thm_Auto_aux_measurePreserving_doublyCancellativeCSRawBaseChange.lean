-- Prove2me | Theorems.hex_e4.hex_db.Thm_Auto_aux_measurePreserving_doublyCancellativeCSRawBaseChange
-- name    : Auto.aux_measurePreserving_doublyCancellativeCSRawBaseChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:52.466925+00:00
-- url     : https://prove2.me/theorems/e4dbc394-f7b9-56d6-9ffc-c896a7d20449
-- title:
--   Auto: aux measure Preserving doubly Cancellative CSRaw Base Change
-- statement:
--   Haar preservation of `aux_doublyCancellativeCSRawBaseChange`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8257-L8264
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8257-L8264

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

theorem Auto.aux_measurePreserving_doublyCancellativeCSRawBaseChange (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeCSRawBaseChange k) volume volume := by sorry
