-- Prove2me | Theorems.hex_e1.hex_8f.Thm_QseriesFormalization_Ch10_star_mod2_is_frobenius
-- name    : QseriesFormalization.Ch10.star_mod2_is_frobenius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:20:20.826956+00:00
-- url     : https://prove2.me/theorems/e18fd5e2-8bef-517c-8a05-459971bc77d0
-- title:
--   Ch10: star mod2 is frobenius
-- statement:
--   The Ch10 construction uses the star mod2 is frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_F4.lean#L61-L64
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_F4.lean#L61-L64

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.star_mod2_is_frobenius (x : PhiInt) :
    toF4 (PhiInt.star x) =
      ((↑(x.a + x.b) : ZMod 2), (↑(-x.b) : ZMod 2)) := by sorry
