-- Prove2me | Theorems.hex_fb.hex_90.Thm_QseriesFormalization_Ch10_eps5_notCongOne
-- name    : QseriesFormalization.Ch10.eps5_notCongOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:44:32.919142+00:00
-- url     : https://prove2.me/theorems/fb900b0a-39ac-5676-aa41-bcc175b06d38
-- title:
--   Ch10: eps5 not Cong One
-- statement:
--   The Ch10 construction uses the eps5 not Cong One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L187-L191
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L187-L191

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.eps5_notCongOne :
    ¬ PhiInt.phiDvd c_2sqrt5 (eps5Mul ⟨1, 0⟩ - ⟨1, 0⟩) := by sorry
