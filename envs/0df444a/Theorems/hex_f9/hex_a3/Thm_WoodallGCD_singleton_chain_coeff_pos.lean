-- Prove2me | Theorems.hex_f9.hex_a3.Thm_WoodallGCD_singleton_chain_coeff_pos
-- name    : WoodallGCD.singleton_chain_coeff_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:46:54.375182+00:00
-- url     : https://prove2.me/theorems/f9a3d006-fdfa-5e51-80e9-e36b7c75e707
-- title:
--   Singleton chain coeff pos: Theorem 38: Singleton active chain (`|I| = 1`) nonnegativity coefficient:
-- statement:
--   Theorem 38: Singleton active chain (`|I| = 1`) nonnegativity coefficient:
--       for any `τ ≥ 3` and `i0, j < τ` with `j ≠ i0`, the inactive-sink coefficient
--       `1_{i0 > j} * τ + j - i0 ≥ 1 > 0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallGCD.singleton_chain_coeff_pos` from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L876-L883

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.singleton_chain_coeff_pos (τ i0 j : Nat) (hi0 : i0 < τ) (_hj : j < τ) (hne : j ≠ i0) :
    (if i0 > j then (τ : Int) else 0) + (j : Int) - (i0 : Int) ≥ 1 := by sorry
