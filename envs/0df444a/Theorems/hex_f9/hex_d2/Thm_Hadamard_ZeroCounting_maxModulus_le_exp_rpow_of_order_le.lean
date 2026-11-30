-- Prove2me | Theorems.hex_f9.hex_d2.Thm_Hadamard_ZeroCounting_maxModulus_le_exp_rpow_of_order_le
-- name    : Hadamard.ZeroCounting.maxModulus_le_exp_rpow_of_order_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:44.320097+00:00
-- url     : https://prove2.me/theorems/f9d2c13d-48de-45df-9fb6-9bf934935f50
-- title:
--   Zero Counting: max Modulus le exp rpow of order le
-- statement:
--   **General-order max-modulus growth bound.**
--
--   If `f` has finite order with `order f ≤ lam`, then for every `ε > 0` there is
--   `R₀` such that for all `r ≥ R₀`, `maxModulus f r ≤ Real.exp (r ^ (lam + ε))`.
--
--   This is the `order ≤ lam` analogue of
--   `maxModulus_le_exp_rpow_of_order_le_one`. The proof is exactly the same: the
--   specific constant `1` in the latter never interacts with the analysis, it is
--   simply the bound on the limsup.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/ZeroCounting.lean#L168-L221
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/ZeroCounting.lean#L168-L221

import Mathlib.Analysis.Complex.JensenFormula
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators
open Hadamard
open Hadamard.ZeroCounting
open Metric MeromorphicOn

theorem Hadamard.ZeroCounting.maxModulus_le_exp_rpow_of_order_le (f : ℂ → ℂ)
    (hf_finite : hasFiniteOrder f) {lam : ℝ} (hf_order_le : order f ≤ lam) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ r : ℝ, R₀ ≤ r →
      maxModulus f r ≤ Real.exp (r ^ (lam + ε)) := by sorry
