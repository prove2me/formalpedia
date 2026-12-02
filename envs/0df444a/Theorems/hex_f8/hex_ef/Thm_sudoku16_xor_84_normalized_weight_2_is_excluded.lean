-- Prove2me | Theorems.hex_f8.hex_ef.Thm_sudoku16_xor_84_normalized_weight_2_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_2_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:14.486605+00:00
-- url     : https://prove2.me/theorems/f8efde41-dec6-595b-8ef1-cca9eb89566d
-- title:
--   84-clue XOR Sudoku case 2 — weight 2
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 2. The sixteen panel sizes, in normalized order, are 6, 6, 6, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 2 of the finite classification. Its computational audit entry is `whole-2`, with 197,031 initial clauses and 947,491 independently replayed deductions. Input SHA-256 `a5f95cc2eb684aae593d1513379af77d8ebb55b8b6d6d7f402b41bc6340521d4`. Proof stream SHA-256 `8f776128dee18981e7883d5d21b3063006212d6950373470c5a1ed301816fcb0`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 2; audit.json, job whole-2.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_2_is_excluded : sudoku16_xor_84_normalized_case 2 := by sorry
