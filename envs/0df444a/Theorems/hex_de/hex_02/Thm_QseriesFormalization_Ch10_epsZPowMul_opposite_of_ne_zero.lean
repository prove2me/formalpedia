-- Prove2me | Theorems.hex_de.hex_02.Thm_QseriesFormalization_Ch10_epsZPowMul_opposite_of_ne_zero
-- name    : QseriesFormalization.Ch10.epsZPowMul_opposite_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:54:01.383533+00:00
-- url     : https://prove2.me/theorems/de021495-325b-5889-b5fc-7b461d56287d
-- title:
--   Ch10: eps ZPow Mul opposite of ne zero
-- statement:
--   The Ch10 construction uses the eps ZPow Mul opposite of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_OneAtom.lean#L148-L158
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_OneAtom.lean#L148-L158

import Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.epsZPowMul_opposite_of_ne_zero {m : Int} {x : PhiInt}
    (hm : m ≠ 0) (hx : SameWindowSign x) :
    OppositeWindowSign (epsZPowMul m x) := by sorry
