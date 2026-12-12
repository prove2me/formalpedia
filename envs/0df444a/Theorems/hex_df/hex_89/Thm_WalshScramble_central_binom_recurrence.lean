-- Prove2me | Theorems.hex_df.hex_89.Thm_WalshScramble_central_binom_recurrence
-- name    : WalshScramble.central_binom_recurrence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:33:54.941513+00:00
-- url     : https://prove2.me/theorems/df8972db-39ab-5c41-8b13-3d2f9a5d24ff
-- title:
--   Central binom recurrence: Exact central-binomial recurrence: `(m + 1) * C(2m + 2, m + 1) = 2 * (2m + 1) * C(2m, m)`
-- statement:
--   Exact central-binomial recurrence: `(m + 1) * C(2m + 2, m + 1) = 2 * (2m + 1) * C(2m, m)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.central_binom_recurrence` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L717-L732

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.central_binom_recurrence (m : Nat) :
    (m + 1) * binom (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * binom (2 * m) m := by sorry
