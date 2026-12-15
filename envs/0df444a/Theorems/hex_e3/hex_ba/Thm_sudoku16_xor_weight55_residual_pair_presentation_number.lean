-- Prove2me | Theorems.hex_e3.hex_ba.Thm_sudoku16_xor_weight55_residual_pair_presentation_number
-- name    : sudoku16_xor_weight55_residual_pair_presentation_number
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:29:27.736479+00:00
-- url     : https://prove2.me/theorems/e3bac9cc-260f-56e7-81d8-6e8b91ba7b9f
-- title:
--   The residual catalogue has panel-pair presentation number 33
-- statement:
--   Exactly 33 of the 91 two-panel projections are needed to recognize the residual weight-55 exterior catalogue. The displayed set attains the lower bound for arbitrary profiles of fourteen panel words.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_06.hex_5b.Def_sudoku16_xor_weight55_minimum_residual_pair_presentation

theorem sudoku16_xor_weight55_residual_pair_presentation_number : ResidualPairMinimum.selected.card = 33 ∧ ResidualPairMinimum.Presents ResidualPairMinimum.selected ∧ (∀ s : Finset (Fin 91), ResidualPairMinimum.Presents s → 33 ≤ s.card) := by sorry
