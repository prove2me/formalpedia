-- Prove2me | Theorems.hex_e6.hex_10.Thm_QseriesFormalization_Ch10_epsMul_eq_mul
-- name    : QseriesFormalization.Ch10.epsMul_eq_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:43:30.075935+00:00
-- url     : https://prove2.me/theorems/e6100e1e-c631-5899-9b56-82143199e0f4
-- title:
--   Ch10: eps Mul eq mul
-- statement:
--   The Ch10 construction uses the eps Mul eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L25-L29
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L25-L29

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.epsMul_eq_mul (x : PhiInt) : epsMul x = PhiInt.eps * x := by sorry
