-- Prove2me | Theorems.hex_e8.hex_08.Thm_Hadamard_order_le_of_forall_pos_eventually_maxModulus_le_exp_rpow_add
-- name    : Hadamard.order_le_of_forall_pos_eventually_maxModulus_le_exp_rpow_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:06:06.782953+00:00
-- url     : https://prove2.me/theorems/e808132d-94ea-475b-b2de-0de25cea4fdd
-- title:
--   Hadamard: order le of forall pos eventually max Modulus le exp rpow add
-- statement:
--   The Hadamard construction uses the order le of forall pos eventually max Modulus le exp rpow add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/OrderFromMaxModulus.lean#L155-L165
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/OrderFromMaxModulus.lean#L155-L165

import Mathlib.Order.LiminfLimsup
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
set_option autoImplicit false
open Hadamard
open Complex Real Filter

theorem Hadamard.order_le_of_forall_pos_eventually_maxModulus_le_exp_rpow_add
    (f : ℂ → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f)
    (h : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r : ℝ in atTop, maxModulus f r ≤ Real.exp (r ^ (ρ + ε))) :
    order f ≤ ρ := by sorry
