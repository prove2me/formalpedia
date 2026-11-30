-- Prove2me | Theorems.hex_f9.hex_fd.Thm_Auto_aux_gammaGaussian_nonneg
-- name    : Auto.aux_gammaGaussian_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:35:32.693502+00:00
-- url     : https://prove2.me/theorems/f9fdc2f7-00ad-5b47-ab58-ba00b51feb3c
-- title:
--   Auto: aux gamma Gaussian nonneg
-- statement:
--   This auxiliary positivity fact is used when estimating the Gaussian-difference part of
--   the `H` multiplier.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L502-L508
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L502-L508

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

theorem Auto.aux_gammaGaussian_nonneg {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) :
    0 ≤ gammaGaussian γ i j v := by sorry
