-- Prove2me | Theorems.hex_ff.hex_1e.Thm_QEC_Coding_TannerLiftedProduct_JacobiTripleProductCore_product_sum_expansion
-- name    : QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore.product_sum_expansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:13:17.666843+00:00
-- url     : https://prove2.me/theorems/ff1ebc58-988e-49be-8d26-0209e286b722
-- title:
--   Jacobi Triple Product Core: product sum expansion
-- statement:
--   The Jacobi Triple Product Core construction uses the product sum expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiTripleProductCore.lean#L1046-L1049
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiTripleProductCore.lean#L1046-L1049

import Mathlib
import Definitions.hex_26.hex_84.Def_QEC_Coding_ExpanderCodes_JacobiTripleProductCore
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore
attribute [local instance] QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore._p2m_local_instance_23589ab013_50
open PowerSeries

theorem QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore.product_sum_expansion (x : R) : letI := piTop;
    qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-x * q) (q ^ 2) =
    ∑' k : ℕ, q ^ (k ^ 2) * x ^ k * qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) := by sorry
