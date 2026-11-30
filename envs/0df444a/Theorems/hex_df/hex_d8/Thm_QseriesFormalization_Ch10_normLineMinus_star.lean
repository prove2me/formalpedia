-- Prove2me | Theorems.hex_df.hex_d8.Thm_QseriesFormalization_Ch10_normLineMinus_star
-- name    : QseriesFormalization.Ch10.normLineMinus_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:15:21.809139+00:00
-- url     : https://prove2.me/theorems/dfd8a267-a00e-5662-90d1-f0339c89f657
-- title:
--   Ch10: norm Line Minus star
-- statement:
--   The Ch10 construction uses the norm Line Minus star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L64-L67
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L64-L67

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.normLineMinus_star (p : Nat) (t : ZMod p) (x : PhiInt) :
    normLineMinus p t (PhiInt.star x) = normLinePlus p t x := by sorry
