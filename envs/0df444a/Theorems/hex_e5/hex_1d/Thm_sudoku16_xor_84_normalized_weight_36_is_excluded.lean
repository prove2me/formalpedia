-- Prove2me | Theorems.hex_e5.hex_1d.Thm_sudoku16_xor_84_normalized_weight_36_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_36_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:23.542227+00:00
-- url     : https://prove2.me/theorems/e51db53a-82a8-5049-9b53-57f955a59ed3
-- title:
--   84-clue XOR Sudoku case 34 — weight 36
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 34. The sixteen panel sizes, in normalized order, are 6, 8, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 34 of the finite classification. Its computational audit entry is `whole-36`, with 201,151 initial clauses and 359,916 independently replayed deductions. Input SHA-256 `3208bda5550be20df44dd18f6c825dbefc9c7059d33afa03c28dbfce60ab390b`. Proof stream SHA-256 `6b8e7aee0d733bd06472e6962e8c677fb04a444720a6701f7f25be29741f36c1`. A complete Lean proof of this geometric statement closes the branch.
--
--   ### Existing formal results and proof sources
--
--   A complete local Lean proof of this exact indexed statement is available for transfer to Prove2Me. The archive contains its transitive Lean source dependencies, the pinned environment, and separate replay instructions for index 34 (weight 36). Run `lake env python check.py 34` from the extracted directory after fetching the pinned Mathlib cache. Archive SHA-256 `34652e3829a4d5f436b40fc7b4abe966dc63c596f9422406887ec70dbc750977`. [Download the Lean proof sources](https://github.com/gperdigao/xor-sudoku-85/releases/download/audit-v1/lean-families-36-and-49.zip)
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 34; audit.json, job whole-36.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_36_is_excluded : sudoku16_xor_84_normalized_case 34 := by sorry
