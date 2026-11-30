-- Prove2me | Theorems.hex_f0.hex_36.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalZeroNormalization_finite
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalZeroNormalization_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T12:34:12.874732+00:00
-- url     : https://prove2.me/theorems/f0363be6-1d73-4800-bc54-ceffe9c3f326
-- title:
--   Tanner Lifted Product: lps Original Zero Normalization finite
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Zero Normalization finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalZeroDifferentialLattice.lean#L44-L45
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalZeroDifferentialLattice.lean#L44-L45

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

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalZeroNormalization_finite : Module.Finite P R := by sorry
