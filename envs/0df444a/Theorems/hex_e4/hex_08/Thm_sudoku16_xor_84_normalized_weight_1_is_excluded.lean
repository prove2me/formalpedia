-- Prove2me | Theorems.hex_e4.hex_08.Thm_sudoku16_xor_84_normalized_weight_1_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_1_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:14.126379+00:00
-- url     : https://prove2.me/theorems/e408c084-9674-5188-af18-8b5f85290262
-- title:
--   84-clue XOR Sudoku case 1 — weight 1
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 1. The sixteen panel sizes, in normalized order, are 6, 6, 6, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 1 of the finite classification. Its computational audit entry is `whole-1`, with 197,031 initial clauses and 496,070 independently replayed deductions. Input SHA-256 `10c7589fe07d40a8bde74e8b727f98ff36d6c333c6b9e1074e6fca0923131c01`. Proof stream SHA-256 `b46926b09c78b569d77831b0cd35f0421550df9da70ceabe040b538b00866dcd`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 1; audit.json, job whole-1.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_1_is_excluded : sudoku16_xor_84_normalized_case 1 := by sorry
