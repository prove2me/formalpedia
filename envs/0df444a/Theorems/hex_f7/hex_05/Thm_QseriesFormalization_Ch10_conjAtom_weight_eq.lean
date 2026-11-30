-- Prove2me | Theorems.hex_f7.hex_05.Thm_QseriesFormalization_Ch10_conjAtom_weight_eq
-- name    : QseriesFormalization.Ch10.conjAtom_weight_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:39:37.813496+00:00
-- url     : https://prove2.me/theorems/f705472f-cc12-5291-b4f9-c0eeae1b7362
-- title:
--   Ch10: conj Atom weight eq
-- statement:
--   The explicit conjugate pair has the same full `BWeight`.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SignCoherence.lean#L60-L86
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SignCoherence.lean#L60-L86

import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.conjAtom_weight_eq (k t : Int) (h : InCones k (2 * t)) :
    BWeight k (2 * t) = BWeight t (2 * k) := by sorry
