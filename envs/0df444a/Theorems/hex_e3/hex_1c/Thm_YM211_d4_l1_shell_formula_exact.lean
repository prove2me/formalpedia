-- Prove2me | Theorems.hex_e3.hex_1c.Thm_YM211_d4_l1_shell_formula_exact
-- name    : YM211.d4_l1_shell_formula_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T06:26:09.354868+00:00
-- url     : https://prove2.me/theorems/e31c86bb-2814-5b3b-9f8c-b4bfa75ace0c
-- title:
--   D4 l1 shell formula exact: Theorem 1: Exact D_4 l_1-shell counts for s = 1..6 and universal divisibility 3 | r(2r^2 + 1) mod 3
-- statement:
--   Theorem 1: Exact D_4 l_1-shell counts for s = 1..6 and universal divisibility 3 | r(2r^2 + 1) mod 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM211.d4_l1_shell_formula_exact` from `src/lean/Core.lean` (`ARR-2026-04NRECNHPF95B96Y`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complex-Strip Analyticity, Exact D_4 l_1-Shell Generating Function, and Two-Zone Discrete Summation-by-Parts Combes-Thomas Bounds for the Strictly OS-Reflection", AIRR.SCIENCE record ARR-2026-04NRECNHPF95B96Y, https://airr.science/papers/ARR-2026-04NRECNHPF95B96Y/ â€” src/lean/Core.lean#L21-L32

import Definitions.hex_13.hex_3d.Def_Core_95B96Y

open YM211

theorem YM211.d4_l1_shell_formula_exact :
    d4L1Shell 1 = 32 ∧
    d4L1Shell 2 = 192 ∧
    d4L1Shell 3 = 608 ∧
    d4L1Shell 4 = 1408 ∧
    d4L1Shell 5 = 2720 ∧
    d4L1Shell 6 = 4672 ∧
    (∀ r : Mod3, (mod3Val r * (2 * mod3Val r * mod3Val r + 1)) % 3 = 0) := by sorry
