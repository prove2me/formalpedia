-- Prove2me | Theorems.hex_f9.hex_fc.Thm_QseriesFormalization_Ch10_discreteLog_star_eq_double
-- name    : QseriesFormalization.Ch10.discreteLog_star_eq_double
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:20:20.742156+00:00
-- url     : https://prove2.me/theorems/f9fc7cd8-65f2-5310-80e9-2bed5523b031
-- title:
--   Ch10: discrete Log star eq double
-- statement:
--   The Ch10 construction uses the discrete Log star eq double property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_F4.lean#L66-L70
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_F4.lean#L66-L70

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.discreteLog_star_eq_double :
    ∀ p : ZMod 2 × ZMod 2, p ≠ (0, 0) →
    discreteLog (p.1 + p.2, p.2) = 2 * discreteLog p := by sorry
