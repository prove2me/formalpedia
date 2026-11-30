-- Prove2me | Theorems.hex_fb.hex_2d.Thm_Hadamard_OrderOne_sum_multiplicity_zeros_le_of_order_le
-- name    : Hadamard.OrderOne.sum_multiplicity_zeros_le_of_order_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:13:05.134597+00:00
-- url     : https://prove2.me/theorems/fb2d2ebe-9d37-460d-a582-1d4b6c990ade
-- title:
--   Order One: sum multiplicity zeros le of order le
-- statement:
--   **General-order multiplicity-weighted zero counting.**
--
--   This is the `order f ≤ lam` analogue of `sum_multiplicity_zeros_le_of_order_le_one`.
--   The proof is identical except we use the general max-modulus growth bound
--   `maxModulus_le_exp_rpow_of_order_le` instead of its order-1 specialization.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/ZeroCountingBounds.lean#L532-L783
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/ZeroCountingBounds.lean#L532-L783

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

theorem Hadamard.OrderOne.sum_multiplicity_zeros_le_of_order_le
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f) {lam : ℝ} (hf_order_le : order f ≤ lam)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℝ, ∀ r : ℝ, R₀ ≤ r →
        (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0) ≤
          ((2 * r) ^ (lam + ε) - Real.log ‖f 0‖) / Real.log 2 := by sorry
