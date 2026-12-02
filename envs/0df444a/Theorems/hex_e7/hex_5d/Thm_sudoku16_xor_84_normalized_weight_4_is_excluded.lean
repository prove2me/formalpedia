-- Prove2me | Theorems.hex_e7.hex_5d.Thm_sudoku16_xor_84_normalized_weight_4_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_4_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:15.141456+00:00
-- url     : https://prove2.me/theorems/e75dd74d-7f5f-55e9-8365-d331e7acbbdb
-- title:
--   84-clue XOR Sudoku case 4 — weight 4
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 4. The sixteen panel sizes, in normalized order, are 6, 6, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 4 of the finite classification. Its computational audit entry is `whole-4`, with 198,467 initial clauses and 440,227 independently replayed deductions. Input SHA-256 `82d404619491c6ad9abcff035d78a3e91d671727726ef47847abfb6d59b40ad9`. Proof stream SHA-256 `f1373e4f64303454206dc683cdf03fd8e72d9fa192145f523197381cefefd5b7`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 4; audit.json, job whole-4.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_4_is_excluded : sudoku16_xor_84_normalized_case 4 := by sorry
