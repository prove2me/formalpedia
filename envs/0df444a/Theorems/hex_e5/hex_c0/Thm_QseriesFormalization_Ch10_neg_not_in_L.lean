-- Prove2me | Theorems.hex_e5.hex_c0.Thm_QseriesFormalization_Ch10_neg_not_in_L
-- name    : QseriesFormalization.Ch10.neg_not_in_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:11:22.882168+00:00
-- url     : https://prove2.me/theorems/e5c0e188-b8e0-5c35-a908-34efbe592f1e
-- title:
--   Ch10: neg not in L
-- statement:
--   The Ch10 construction uses the neg not in L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_OneAtom.lean#L188-L192
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_OneAtom.lean#L188-L192

import Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.neg_not_in_L (x : PhiInt) (hx : InL x) : ¬ InL (-x) := by sorry
