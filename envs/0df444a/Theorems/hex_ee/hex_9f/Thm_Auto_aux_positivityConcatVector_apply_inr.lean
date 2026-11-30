-- Prove2me | Theorems.hex_ee.hex_9f.Thm_Auto_aux_positivityConcatVector_apply_inr
-- name    : Auto.aux_positivityConcatVector_apply_inr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:43.800952+00:00
-- url     : https://prove2.me/theorems/ee9f38e9-d501-424e-b68b-aa405ebcdaa5
-- title:
--   Auto: aux positivity Concat Vector apply inr
-- statement:
--   Auxiliary evaluation of `concatVector` at a tail index, used alongside
--   `aux_positivityConcatVector_apply_inl`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9513-L9520
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9513-L9520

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

theorem Auto.aux_positivityConcatVector_apply_inr (n m : ℕ) (hmn : m ≤ n)
    (c : RealVector m) (t : RealVector (n - m)) (s : Fin (n - m)) :
    concatVector n m hmn c t (aux_concatIndexEquiv n m hmn (Sum.inr s)) = t s := by sorry
