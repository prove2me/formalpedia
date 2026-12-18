-- Prove2me | Theorems.hex_f4.hex_19.Thm_sudoku16_xor_weight55_paired_panel_cases_without_1c82
-- name    : sudoku16_xor_weight55_paired_panel_cases_without_1c82
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:37:31.66841+00:00
-- url     : https://prove2.me/theorems/f41977e3-22ee-5af1-b43e-ea693f753a4c
-- title:
--   The 756 remaining paired-panel cases after the 0x1c82 exclusion
-- statement:
--   In the weight-55 core, rule out ordered pairs with the first word among the 28 candidates and the second among the 27 candidates other than 0x1c82. Each case fixes all 32 cells of the two panels.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Definitions.hex_5b.hex_c0.Def_sudoku16_xor_weight55_paired_panel_patterns

theorem sudoku16_xor_weight55_paired_panel_cases_without_1c82 : ∀ u ∈ Weight55Panels.patterns, ∀ v ∈ Weight55Panels.patterns.filter (· != 0x1c82), ∀ a : Nat → Bool, Weight55Panels.Matches a 7 u → Weight55Panels.Matches a 13 v → ¬ (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) := by sorry
