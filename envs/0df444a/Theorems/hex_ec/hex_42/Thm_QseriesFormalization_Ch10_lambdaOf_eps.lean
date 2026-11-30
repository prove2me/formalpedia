-- Prove2me | Theorems.hex_ec.hex_42.Thm_QseriesFormalization_Ch10_lambdaOf_eps
-- name    : QseriesFormalization.Ch10.lambdaOf_eps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:36:31.856504+00:00
-- url     : https://prove2.me/theorems/ec422f5c-98dd-44d4-8ccd-bb41a92287f6
-- title:
--   Ch10: lambda Of eps
-- statement:
--   The Ch10 construction uses the lambda Of eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaInvariant.lean#L36-L40
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaInvariant.lean#L36-L40

import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.lambdaOf_eps (x : PhiInt) (hx : toF4 x ≠ (0, 0)) :
    lambdaOf (PhiInt.eps * x) = lambdaOf x + 1 := by sorry
