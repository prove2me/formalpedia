-- Prove2me | Theorems.hex_e3.hex_4b.Thm_sudoku16_xor_84_weight_56_opposite_orientation_4_is_excluded
-- name    : sudoku16_xor_84_weight_56_opposite_orientation_4_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:35.166681+00:00
-- url     : https://prove2.me/theorems/e34b0169-2bf1-5865-9627-5da394495c26
-- title:
--   84-clue XOR Sudoku case 67 — weight 56, opposite orientation 4
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 67. The first partition has normalized weight 56. In the opposite partition, the six-clue panels occupy exactly mask number 4 in the published list of eight masks, with five clues in every other panel. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 67 of the finite classification. Its computational audit entry is `transversal-4`, with 31,239 initial clauses and 938,401 independently replayed deductions. Input SHA-256 `ebc612f97a421ae87e77f7bb67b5db6a22c9dec1147607d8abd3e03f4d0bf35d`. Proof stream SHA-256 `fadd3363538b11514f087a57ac462b13777c73ef5903d40a12614f3080809a4a`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 67; audit.json, job transversal-4.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_weight_56_opposite_orientation_4_is_excluded : sudoku16_xor_84_normalized_case 67 := by sorry
