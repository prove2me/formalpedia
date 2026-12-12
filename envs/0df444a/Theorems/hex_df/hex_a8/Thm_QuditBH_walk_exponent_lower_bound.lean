-- Prove2me | Theorems.hex_df.hex_a8.Thm_QuditBH_walk_exponent_lower_bound
-- name    : QuditBH.walk_exponent_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:59:19.04553+00:00
-- url     : https://prove2.me/theorems/dfa80260-e1d8-56f4-8b54-0520a6b29e5b
-- title:
--   Walk exponent lower bound: Universal BH exponent lower bound for ALL `d >= 2`:
-- statement:
--   Universal BH exponent lower bound for ALL `d >= 2`:
--       `4 * m(d) * (k(d) + 2) >= d^2 + 4d`, proving
--       `m(d) * (k(d) + 2) / (2d) >= d/8 + 1/2` and `BH_{M_K, HW}^{<= d} >= K^{d/8 + 1/2}`
--       for EVERY `K >= 2` and EVERY `d >= 2` without exception.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.walk_exponent_lower_bound` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L438-L447

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.walk_exponent_lower_bound (d : Nat) (hd : 2 <= d) :
    d * d + 4 * d <= 4 * walkM d * (walkK d + 2) := by sorry
