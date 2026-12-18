-- Prove2me | Theorems.hex_de.hex_e9.Thm_sudoku16_xor_weight55_projection_outside_eight_cell_branch
-- name    : sudoku16_xor_weight55_projection_outside_eight_cell_branch
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:55:51.145635+00:00
-- url     : https://prove2.me/theorems/dee980e0-d8d9-5dd3-9ec7-6f7cf9819bf8
-- title:
--   The 349 remaining signatures outside the eight-cell branch
-- statement:
--   Every exterior model missing at least one of the eight specified cells matches an eight-panel signature of a catalogue entry also missing at least one of them.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_33.hex_89.Def_sudoku16_xor_weight55_eight_cell_switch_family

theorem sudoku16_xor_weight55_projection_outside_eight_cell_branch : ∀ a : Nat → Bool, Weight55Exterior.Model a → ¬ Weight55Switch.Anchored a → ∃ t : Fin 397, ¬ Weight55Switch.Anchored (Weight55Exterior.layout t) ∧ ExteriorKeys.Matches a t := by sorry
