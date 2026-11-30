-- Prove2me | Theorems.hex_e6.hex_c3.Thm_Hadamard_OrderOne_mem_divisor_support_of_simple_zero
-- name    : Hadamard.OrderOne.mem_divisor_support_of_simple_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:12:47.63583+00:00
-- url     : https://prove2.me/theorems/e6c35989-342e-4d35-8811-e88f13c6dbc2
-- title:
--   Order One: mem divisor support of simple zero
-- statement:
--   The Order One construction uses the mem divisor support of simple zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/ZeroCountingBounds.lean#L29-L54
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/ZeroCountingBounds.lean#L29-L54

import Mathlib.Data.Set.Card
import Mathlib.Analysis.Analytic.Order
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
import Definitions.hex_9f.hex_16.Def_Hadamard_ZeroSet
import Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
set_option autoImplicit false
open scoped BigOperators
open Hadamard
open Complex Real Filter Metric MeromorphicOn
open Hadamard.OrderOne

theorem Hadamard.OrderOne.mem_divisor_support_of_simple_zero
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R : ℝ} (_hR : 0 < R) {u : ℂ}
    (hu_mem : u ∈ closedBall (0 : ℂ) |R|)
    (hu0 : f u = 0) (hu' : deriv f u ≠ 0) :
    u ∈ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|)).support := by sorry
