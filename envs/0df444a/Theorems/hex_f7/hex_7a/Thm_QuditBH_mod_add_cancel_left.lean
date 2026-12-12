-- Prove2me | Theorems.hex_f7.hex_7a.Thm_QuditBH_mod_add_cancel_left
-- name    : QuditBH.mod_add_cancel_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:55:47.507599+00:00
-- url     : https://prove2.me/theorems/f77ad81f-d3a4-5041-bf36-29b06b67e47e
-- title:
--   Mod add cancel left: Helper: cancellation of addition modulo an arbitrary modulus `K` for residues `< K`
-- statement:
--   Helper: cancellation of addition modulo an arbitrary modulus `K` for residues `< K`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.mod_add_cancel_left` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L40-L59

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.mod_add_cancel_left (K u v1 v2 : Nat)
    (hv1 : v1 < K) (hv2 : v2 < K)
    (h : (u + v1) % K = (u + v2) % K) : v1 = v2 := by sorry
