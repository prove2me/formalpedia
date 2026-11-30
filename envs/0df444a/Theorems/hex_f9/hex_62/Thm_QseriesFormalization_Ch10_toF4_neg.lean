-- Prove2me | Theorems.hex_f9.hex_62.Thm_QseriesFormalization_Ch10_toF4_neg
-- name    : QseriesFormalization.Ch10.toF4_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:36:46.313126+00:00
-- url     : https://prove2.me/theorems/f9627e8b-05fb-5661-b9de-1df0dda68046
-- title:
--   Ch10: to F4 neg
-- statement:
--   The Ch10 construction uses the to F4 neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaInvariant.lean#L50-L52
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaInvariant.lean#L50-L52

import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.toF4_neg (x : PhiInt) : toF4 (-x) = toF4 x := by sorry
