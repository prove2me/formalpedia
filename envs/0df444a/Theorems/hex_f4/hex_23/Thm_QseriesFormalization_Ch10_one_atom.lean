-- Prove2me | Theorems.hex_f4.hex_23.Thm_QseriesFormalization_Ch10_one_atom
-- name    : QseriesFormalization.Ch10.one_atom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:11:29.321132+00:00
-- url     : https://prove2.me/theorems/f423ed64-839d-51a8-82d1-b8e3f0835431
-- title:
--   Ch10: one atom
-- statement:
--   One cone point in a fixed associate class.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_OneAtom.lean#L202-L235
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_OneAtom.lean#L202-L235

import Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.one_atom : ∀ (k r k' r' : Int),
    InCones k r → InCones k' r' →
    sameIdeal (beta k r) (beta k' r') →
    PhiInt.norm (beta k r) = PhiInt.norm (beta k' r') →
    k = k' ∧ r = r' := by sorry
