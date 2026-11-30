-- Prove2me | Theorems.hex_f0.hex_60.Thm_QseriesFormalization_Ch10_splitPrimeCert_toF4_ne_zero
-- name    : QseriesFormalization.Ch10.splitPrimeCert_toF4_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:02:01.459105+00:00
-- url     : https://prove2.me/theorems/f060bd42-d3eb-5ab3-8bca-9c40c7a69a33
-- title:
--   Ch10: split Prime Cert to F4 ne zero
-- statement:
--   The Ch10 construction uses the split Prime Cert to F4 ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrime.lean#L75-L77
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrime.lean#L75-L77

import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
import Mathlib.Data.ZMod.Basic
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.splitPrimeCert_toF4_ne_zero {p : Nat} (c : SplitPrimeCert p) :
    toF4 c.π ≠ (0, 0) := by sorry
