-- Prove2me | Theorems.hex_f1.hex_96.Thm_SumsDifferences_closed_form_lt_degree21
-- name    : SumsDifferences.closed_form_lt_degree21
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:15:32.341889+00:00
-- url     : https://prove2.me/theorems/f19618a8-c93f-4e0a-80be-2c23ae6a2ae1
-- title:
--   Sums Differences: closed form lt degree21
-- statement:
--   The bound of Corollary 1.3 is smaller than `2 − 1/λ₂₁ = 50808459084/38714944141`, where
--   `λ₂₁ = 38714944141/26621429198`; the difference is about `1.2·10⁻¹¹`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L226-L231
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L226-L231

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences

theorem SumsDifferences.closed_form_lt_degree21 :
    (13524 * exp 1 - 7359) / (9451 * exp 1 - 3286) < 50808459084 / 38714944141 := by sorry
