-- Prove2me | Theorems.hex_f8.hex_86.Thm_QseriesFormalization_Ch10_two_dvd_mul_succ
-- name    : QseriesFormalization.Ch10.two_dvd_mul_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:28:14.073345+00:00
-- url     : https://prove2.me/theorems/f886e234-de20-58df-9ab5-8770aa12fae7
-- title:
--   Ch10: two dvd mul succ
-- statement:
--   The Ch10 construction uses the two dvd mul succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L19-L20
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L19-L20

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.two_dvd_mul_succ (r : Int) : 2 ∣ r * (r + 1) := by sorry
