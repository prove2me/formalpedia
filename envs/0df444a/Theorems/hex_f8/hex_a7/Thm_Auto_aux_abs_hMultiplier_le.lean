-- Prove2me | Theorems.hex_f8.hex_a7.Thm_Auto_aux_abs_hMultiplier_le
-- name    : Auto.aux_abs_hMultiplier_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:34:31.774132+00:00
-- url     : https://prove2.me/theorems/f8a7f713-6076-57bb-90f8-57b1c0284e53
-- title:
--   Auto: aux abs h Multiplier le
-- statement:
--   This auxiliary estimate reduces the kernel bound to estimates for the two factors of
--   $s_\gamma$ and the two Gaussian terms.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L532-L551
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L532-L551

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

theorem Auto.aux_abs_hMultiplier_le {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) :
    |hMultiplier γ i j v| ≤
      |sMultiplier γ i j v.1| * |sMultiplier γ i j v.2| +
        gammaGaussian γ i (j - 1) v + gammaGaussian γ i j v := by sorry
