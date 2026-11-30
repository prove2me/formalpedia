-- Prove2me | Theorems.hex_f7.hex_bf.Thm_QEC_Coding_BalancedProduct_LiftedProductDuality_swapWord_inl_apply
-- name    : QEC.Coding.BalancedProduct.LiftedProductDuality.swapWord_inl_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T18:06:49.73301+00:00
-- url     : https://prove2.me/theorems/f7bf9958-fd0e-483b-8e61-49bce89f6413
-- title:
--   Lifted Product Duality: swap Word inl apply
-- statement:
--   The Lifted Product Duality construction uses the swap Word inl apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/LiftedProductDuality.lean#L26-L28
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/LiftedProductDuality.lean#L26-L28

import Definitions.hex_d0.hex_14.Def_QEC_Coding_ChainComplex_Cohomology
import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Definitions.hex_af.hex_94.Def_QEC_Coding_BalancedProduct_Cyclic
import Definitions.hex_46.hex_cc.Def_QEC_Coding_BalancedProduct_LiftedProductDuality
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.LiftedProductDuality
open QEC.Coding
universe u v

theorem QEC.Coding.BalancedProduct.LiftedProductDuality.swapWord_inl_apply {F A B : Type*}
    (z : Word F (Sum A B)) (b : B) :
    swapWord z (Sum.inl b) = z (Sum.inr b) := by sorry

attribute [defeq] QEC.Coding.BalancedProduct.LiftedProductDuality.swapWord_inl_apply
