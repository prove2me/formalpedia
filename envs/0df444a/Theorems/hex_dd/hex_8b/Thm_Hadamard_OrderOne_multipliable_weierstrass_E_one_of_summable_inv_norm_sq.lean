-- Prove2me | Theorems.hex_dd.hex_8b.Thm_Hadamard_OrderOne_multipliable_weierstrass_E_one_of_summable_inv_norm_sq
-- name    : Hadamard.OrderOne.multipliable_weierstrass_E_one_of_summable_inv_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:03:08.260244+00:00
-- url     : https://prove2.me/theorems/dd8b8632-aadf-4835-8804-151a38a82bb9
-- title:
--   Order One: multipliable weierstrass E one of summable inv norm sq
-- statement:
--   The Order One construction uses the multipliable weierstrass E one of summable inv norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/MultipliableFactors.lean#L97-L107
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/MultipliableFactors.lean#L97-L107

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.multipliable_weierstrass_E_one_of_summable_inv_norm_sq {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i => (1 : ℝ) / ‖z i‖ ^ 2))
    (s : ℂ) :
    Multipliable (fun i : ι => weierstrass_E 1 (s / z i)) := by sorry
