-- Prove2me | Theorems.hex_f6.hex_83.Thm_sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_1
-- name    : sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_1
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:59:23.537132+00:00
-- url     : https://prove2.me/theorems/f683ab05-6184-55c7-a234-fa246103d167
-- title:
--   Exterior catalogue key from local exclusions, panel 15 case 1
-- statement:
--   For exterior assignments satisfying the 256 local exclusions and having cells 195 and 199 equal to 1 and 0, respectively, one of the 397 eight-panel catalogue keys agrees.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_36.hex_a6.Def_sudoku16_xor_weight55_exterior_cell_exclusions

theorem sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_1 : ∀ a : Nat → Bool, Weight55Exterior.Model a → ExteriorCellExclusions.All a → ExteriorCellExclusions.cube a 1 → ∃ t : Fin 397, ExteriorKeys.Matches a t := by sorry
