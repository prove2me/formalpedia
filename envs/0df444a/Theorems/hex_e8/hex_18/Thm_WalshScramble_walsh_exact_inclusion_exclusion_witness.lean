-- Prove2me | Theorems.hex_e8.hex_18.Thm_WalshScramble_walsh_exact_inclusion_exclusion_witness
-- name    : WalshScramble.walsh_exact_inclusion_exclusion_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:32:49.751098+00:00
-- url     : https://prove2.me/theorems/e81881c3-64d5-511e-9be8-01df5568cbe2
-- title:
--   Walsh exact inclusion exclusion witness: Theorem 3.2(e) Kernel Witness: Exact Walsh-Hadamard inclusion-exclusion counts for `k = 2, 3, 4, 5`
-- statement:
--   Theorem 3.2(e) Kernel Witness: Exact Walsh-Hadamard inclusion-exclusion counts for `k = 2, 3, 4, 5`
--       (`Q_4`, `Q_8`, `Q_16`, `Q_32`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.walsh_exact_inclusion_exclusion_witness` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L1342-L1354

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.walsh_exact_inclusion_exclusion_witness :
    (2 * binom 4 2 - binom 2 1 * binom 2 1 = 8) ∧
    (3 * binom 8 4 - 3 * (binom 4 2 * binom 4 2) + 18 = 120) ∧
    (120 < 2 ^ 7) ∧
    (4 * binom 16 8 - 6 * (binom 8 4 * binom 8 4) + 4 * 1810 - 648 = 28672) ∧
    (28672 * 8 = 7 * 2 ^ 15) ∧
    (5 * 601080390 + 10 * 44916498 + 3140062 =
     10 * 165636900 + 5 * 11979400 + 1741440992) ∧
    (1741440992 + 32 * 79797697 = 2 ^ 32) ∧
    (1741440992 < 2 ^ 31) := by sorry
