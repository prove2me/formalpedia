-- Prove2me | Theorems.hex_e6.hex_69.Thm_Auto_aux_caseOne_m1_move_twoPi_out
-- name    : Auto.aux_caseOne_m1_move_twoPi_out
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:12:55.544577+00:00
-- url     : https://prove2.me/theorems/e6690879-c395-5a13-bb4e-6fc0d98da16d
-- title:
--   Auto: aux case One m1 move two Pi out
-- statement:
--   Pulls the `2π` in the positive rho estimate outside the minimum.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6411-L6429
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6411-L6429

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_caseOne_m1_move_twoPi_out {A lambda y B : ℝ}
    (hA : 0 ≤ A) (_hlambda : 0 < lambda) (hB : 0 ≤ B) :
    A * min 1 (2 * Real.pi * lambda⁻¹ * |y|) * B ≤
      (2 * Real.pi * A) * min 1 (lambda⁻¹ * |y|) * B := by sorry
