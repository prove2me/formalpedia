-- Prove2me | Theorems.hex_ea.hex_9c.Thm_QseriesFormalization_Ch10_two_mul_E
-- name    : QseriesFormalization.Ch10.two_mul_E
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:23:54.729767+00:00
-- url     : https://prove2.me/theorems/ea9c5ba9-056b-51b5-b9c3-0a714d01f625
-- title:
--   Ch10: two mul E
-- statement:
--   The Ch10 construction uses the two mul E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L42-L43
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L42-L43

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.two_mul_E (k r : Int) : 2 * E k r = Q k r := by sorry
