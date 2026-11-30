-- Prove2me | Theorems.hex_df.hex_2c.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalZeroDifferentialCoefficientRange_finite
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalZeroDifferentialCoefficientRange_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T12:35:08.29771+00:00
-- url     : https://prove2.me/theorems/df2cd67e-ab24-4f2e-b79a-c8a5a7d55553
-- title:
--   Tanner Lifted Product: lps Original Zero Differential Coefficient Range finite
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Zero Differential Coefficient Range finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalZeroDifferentialLattice.lean#L56-L59
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalZeroDifferentialLattice.lean#L56-L59

import Definitions.hex_36.hex_d2.Def_QEC_Coding_ExpanderCodes_LPSOriginalNativeDifferentialComparison
import Definitions.hex_ca.hex_f5.Def_QEC_Coding_ExpanderCodes_LPSOriginalZeroDifferentialLattice
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open QEC.Coding.AlgebraicGeometry
open QEC.Coding.TannerLiftedProduct
noncomputable section
variable (N : ℕ) [NeZero N] (hpos : 0 < N)
local notation "P" => Polynomial ℂ
local notation "J" => FractionRing P
local notation "K" => lpsOriginalGeneratedFunctionField N hpos
local notation "R" => lpsOriginalComplexNormalZeroChart N hpos
attribute [local instance]
  LPSOriginalLocalKaehlerFinitenessDictionary001
  LPSOriginalLocalKaehlerFinitenessDictionary002
  LPSOriginalLocalKaehlerFinitenessDictionary003
  LPSOriginalLocalKaehlerFinitenessDictionary004
  LPSOriginalLocalKaehlerFinitenessDictionary005
  LPSOriginalLocalKaehlerFinitenessDictionary006
  LPSOriginalLocalKaehlerFinitenessDictionary007
  LPSOriginalLocalKaehlerFinitenessDictionary008
  LPSOriginalLocalKaehlerFinitenessDictionary009
  LPSOriginalLocalKaehlerFinitenessDictionary010
  LPSOriginalLocalKaehlerFinitenessDictionary011
  LPSOriginalLocalKaehlerFinitenessDictionary012
  LPSOriginalLocalKaehlerFinitenessDictionary013
  LPSOriginalLocalKaehlerFinitenessDictionary014
  LPSOriginalLocalKaehlerFinitenessDictionary015
  LPSOriginalLocalKaehlerFinitenessDictionary016
  LPSOriginalLocalKaehlerFinitenessDictionary017
  LPSOriginalLocalKaehlerFinitenessDictionary018

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalZeroDifferentialCoefficientRange_finite :
    Module.Finite P (lpsOriginalZeroDifferentialCoefficientMap N hpos).range := by sorry
