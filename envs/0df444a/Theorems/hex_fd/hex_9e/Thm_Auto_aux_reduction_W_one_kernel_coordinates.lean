-- Prove2me | Theorems.hex_fd.hex_9e.Thm_Auto_aux_reduction_W_one_kernel_coordinates
-- name    : Auto.aux_reduction_W_one_kernel_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:45.515988+00:00
-- url     : https://prove2.me/theorems/fd9ee19d-0a22-583e-a04f-9c4537ceacd6
-- title:
--   Auto: aux reduction W one kernel coordinates
-- statement:
--   The `W 1` coordinates of a kernel occurrence after diagonal cancellation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2497-L2505
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2497-L2505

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

theorem Auto.aux_reduction_W_one_kernel_coordinates (w₁ p : ℝ) :
    W 1 (-w₁ - p, w₁ - p) =
      (-Real.sqrt 2 * p, Real.sqrt 2 * w₁) := by sorry
