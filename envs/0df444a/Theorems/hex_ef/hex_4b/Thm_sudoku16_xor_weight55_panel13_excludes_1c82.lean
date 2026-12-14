-- Prove2me | Theorems.hex_ef.hex_4b.Thm_sudoku16_xor_weight55_panel13_excludes_1c82
-- name    : sudoku16_xor_weight55_panel13_excludes_1c82
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:36:44.229594+00:00
-- url     : https://prove2.me/theorems/ef4bc2b8-041a-5f7f-9816-c5c897c33f9c
-- title:
--   The word 0x1c82 is excluded on panel (3,1) in the weight-55 core
-- statement:
--   No model of the 16,854-clause weight-55 core has the five-cell word 0x1c82 on panel (3,1), regardless of the word on panel (1,3).
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Definitions.hex_5b.hex_c0.Def_sudoku16_xor_weight55_paired_panel_patterns

theorem sudoku16_xor_weight55_panel13_excludes_1c82 : ∀ a : Nat → Bool, Weight55Panels.Matches a 13 0x1c82 → ¬ (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) := by sorry
