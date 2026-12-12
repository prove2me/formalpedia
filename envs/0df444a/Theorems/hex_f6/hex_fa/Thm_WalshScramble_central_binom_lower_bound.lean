-- Prove2me | Theorems.hex_f6.hex_fa.Thm_WalshScramble_central_binom_lower_bound
-- name    : WalshScramble.central_binom_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:34:13.286341+00:00
-- url     : https://prove2.me/theorems/f6fa821e-d98f-5366-b07a-31bee686eb21
-- title:
--   Central binom lower bound: Theorem 3.2(c), Lemma 2 (Lower Bound ensuring `|C_σ| < 2^(2^k - k) <= |S_k|`):
-- statement:
--   Theorem 3.2(c), Lemma 2 (Lower Bound ensuring `|C_σ| < 2^(2^k - k) <= |S_k|`):
--       For every `m >= 1`, `2^(2m) <= 2m * C(2m, m)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.central_binom_lower_bound` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L995-L1026

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.central_binom_lower_bound (m : Nat) (hm : 1 ≤ m) :
    2 ^ (2 * m) ≤ 2 * m * binom (2 * m) m := by sorry
