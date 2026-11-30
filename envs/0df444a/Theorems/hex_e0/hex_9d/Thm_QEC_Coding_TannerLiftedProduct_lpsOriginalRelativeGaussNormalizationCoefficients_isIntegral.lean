-- Prove2me | Theorems.hex_e0.hex_9d.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRelativeGaussNormalizationCoefficients_isIntegral
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationCoefficients_isIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:58:58.613868+00:00
-- url     : https://prove2.me/theorems/e09d9415-7b46-4825-8af4-a9075665d916
-- title:
--   Tanner Lifted Product: lps Original Relative Gauss Normalization Coefficients is Integral
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Relative Gauss Normalization Coefficients is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussSecondUnits.lean#L156-L167
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussSecondUnits.lean#L156-L167

import Definitions.hex_06.hex_bd.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussFrobeniusDescent
import Definitions.hex_ed.hex_6d.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussSecondUnits
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationCoefficients_isIntegral
    (N p : ℕ) [NeZero N] [NeZero p] [NeZero (N*p)] [Fact p.Prime]
    (hNp : p.Coprime N) (h4N : 4 ∣ N) (hN : 0 < N) (hpN : ¬ p ∣ N) :
    (lpsOriginalRelativeGaussNormalizationCoefficients N p hNp h4N hN hpN).IsIntegral := by sorry
