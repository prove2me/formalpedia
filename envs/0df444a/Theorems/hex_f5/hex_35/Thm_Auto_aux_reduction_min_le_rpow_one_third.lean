-- Prove2me | Theorems.hex_f5.hex_35.Thm_Auto_aux_reduction_min_le_rpow_one_third
-- name    : Auto.aux_reduction_min_le_rpow_one_third
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:45:08.563278+00:00
-- url     : https://prove2.me/theorems/f535d910-0f2c-452a-a1dd-c3809a7fa268
-- title:
--   Auto: aux reduction min le rpow one third
-- statement:
--   The elementary one-third power bound used to turn a mean-difference
--   factor into the (2^{-h/3}) gain in bracket domination.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L812-L828
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L812-L828

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_min_le_rpow_one_third {x : ℝ} (hx : 0 ≤ x) :
    min 1 x ≤ Real.rpow x (1 / 3 : ℝ) := by sorry
