-- Prove2me | Theorems.hex_f6.hex_e9.Thm_QseriesFormalization_Ch10_BCoeff_not_multiplicative_witness
-- name    : QseriesFormalization.Ch10.BCoeff_not_multiplicative_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:28:26.411971+00:00
-- url     : https://prove2.me/theorems/f6e9cb77-f3bb-4097-a0aa-7ed913659454
-- title:
--   Ch10: BCoeff not multiplicative witness
-- statement:
--   The coefficient sequence fails multiplicativity on the norm variables
--   `11`, `31`, and `341 = 11 * 31`.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Coeff.lean#L106-L109
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Coeff.lean#L106-L109

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.BCoeff_not_multiplicative_witness :
    BCoeff 34 ≠ BCoeff 1 * BCoeff 3 := by sorry
