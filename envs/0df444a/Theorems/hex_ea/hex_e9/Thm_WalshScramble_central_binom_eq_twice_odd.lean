-- Prove2me | Theorems.hex_ea.hex_e9.Thm_WalshScramble_central_binom_eq_twice_odd
-- name    : WalshScramble.central_binom_eq_twice_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:33:42.740485+00:00
-- url     : https://prove2.me/theorems/eae9fa43-ff70-505c-b3eb-f4ee22430dbf
-- title:
--   Central binom eq twice odd: Exact central-binomial identity: `C(2m + 2, m + 1) = 2 * C(2m + 1, m)`
-- statement:
--   Exact central-binomial identity: `C(2m + 2, m + 1) = 2 * C(2m + 1, m)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.central_binom_eq_twice_odd` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L705-L715

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.central_binom_eq_twice_odd (m : Nat) :
    binom (2 * m + 2) (m + 1) = 2 * binom (2 * m + 1) m := by sorry
