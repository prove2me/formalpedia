-- Prove2me | Theorems.hex_e3.hex_85.Thm_Auto_aux_finCast_succ
-- name    : Auto.aux_finCast_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:26:07.87225+00:00
-- url     : https://prove2.me/theorems/e3853930-eded-4b0d-8498-aed4d3cd4cf3
-- title:
--   Auto: aux fin Cast succ
-- statement:
--   Auxiliary transport of a successor finite index across equal fibre dimensions.
--   It is used in the normalized A² prism-corner identity.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L973-L976
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L973-L976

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

theorem Auto.aux_finCast_succ {a b : ℕ} (e : a = b) (i : Fin a) :
    Fin.cast (congrArg Nat.succ e) i.succ = (Fin.cast e i).succ := by sorry
