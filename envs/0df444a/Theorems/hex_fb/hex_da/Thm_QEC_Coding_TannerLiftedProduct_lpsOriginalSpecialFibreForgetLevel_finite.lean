-- Prove2me | Theorems.hex_fb.hex_da.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalSpecialFibreForgetLevel_finite
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalSpecialFibreForgetLevel_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T09:07:47.075047+00:00
-- url     : https://prove2.me/theorems/fbdac55a-f24f-40c0-9276-81c5ae820ef1
-- title:
--   Tanner Lifted Product: lps Original Special Fibre Forget Level finite
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Special Fibre Forget Level finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalSpecialHecke.lean#L130-L135
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalSpecialHecke.lean#L130-L135

import Definitions.hex_67.hex_10.Def_QEC_Coding_ExpanderCodes_LPSOriginalSecondIntegerHecke
import Definitions.hex_0a.hex_71.Def_QEC_Coding_ExpanderCodes_LPSOriginalSpecialFibreFrobenius
import Definitions.hex_0d.hex_50.Def_QEC_Coding_ExpanderCodes_LPSOriginalSpecialHecke
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QEC.Coding.AlgebraicGeometry.SchemeFrobenius
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalSpecialFibreForgetLevel_finite
    (l N M : ℕ) [Fact l.Prime] [NeZero N] [NeZero M]
    (hNM : N ∣ M) (h4N : 4 ∣ N) (hN : 0 < N) (hM : 0 < M) :
    IsFinite (lpsOriginalSpecialFibreForgetLevel l N M hNM h4N hN hM) := by sorry
