-- Prove2me | Theorems.hex_e1.hex_69.Thm_Hadamard_OrderOne_weierstrass_E_one_div_ne_zero
-- name    : Hadamard.OrderOne.weierstrass_E_one_div_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:52:34.861798+00:00
-- url     : https://prove2.me/theorems/e1694237-3253-5386-a14b-2d41c2c1f58d
-- title:
--   Order One: weierstrass E one div ne zero
-- statement:
--   The Order One construction uses the weierstrass E one div ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean#L43-L48
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean#L43-L48

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.weierstrass_E_one_div_ne_zero {a x : ℂ} (ha : a ≠ 0) (hx : x ≠ a) :
    weierstrass_E 1 (x / a) ≠ 0 := by sorry
