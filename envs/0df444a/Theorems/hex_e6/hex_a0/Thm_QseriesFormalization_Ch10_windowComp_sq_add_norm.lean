-- Prove2me | Theorems.hex_e6.hex_a0.Thm_QseriesFormalization_Ch10_windowComp_sq_add_norm
-- name    : QseriesFormalization.Ch10.windowComp_sq_add_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:23.694012+00:00
-- url     : https://prove2.me/theorems/e6a050b4-de1c-5296-a613-e51e9ecf15eb
-- title:
--   Ch10: window Comp sq add norm
-- statement:
--   The Ch10 construction uses the window Comp sq add norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L17-L21
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L17-L21

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.windowComp_sq_add_norm (x : PhiInt) :
    windowComp x ^ 2 + PhiInt.norm x =
      5 * x.a * (2 * x.a - x.b) := by sorry
