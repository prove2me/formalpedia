-- Prove2me | Theorems.hex_ec.hex_1e.Thm_UnconditionalPebbling_theorem_1_2_wk_unstackable
-- name    : UnconditionalPebbling.theorem_1_2_wk_unstackable
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:57:20.226017+00:00
-- url     : https://prove2.me/theorems/ec1ec9a3-ca54-5774-af66-fa62f773290c
-- title:
--   Theorem 1 2 wk unstackable: **Theorem 1.2(a) (Unstackability of `w^(k)` on `P_k` for EVERY `k ≥ 4`):**
-- statement:
--   **Theorem 1.2(a) (Unstackability of `w^(k)` on `P_k` for EVERY `k ≥ 4`):**
--       For every `k ≥ 4`, `total k (wkCfg k) = 2^k - 4` and `wkCfg k` is UNSTACKABLE on `P_k`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnconditionalPebbling.theorem_1_2_wk_unstackable` from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L1519-L1642

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.theorem_1_2_wk_unstackable (k : Nat) (hk : 4 ≤ k) :
    total k (wkCfg k) = 2 ^ k - 4 ∧ ¬ ∃ cf, PebReach (pathGraph k) (wkCfg k) cf ∧ IsStacked k cf := by sorry
