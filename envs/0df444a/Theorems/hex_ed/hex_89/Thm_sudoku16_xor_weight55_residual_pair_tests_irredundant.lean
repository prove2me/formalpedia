-- Prove2me | Theorems.hex_ed.hex_89.Thm_sudoku16_xor_weight55_residual_pair_tests_irredundant
-- name    : sudoku16_xor_weight55_residual_pair_tests_irredundant
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:14:48.450782+00:00
-- url     : https://prove2.me/theorems/ed89c2e4-c3a1-5c3f-b9e0-ed9b24d8d10f
-- title:
--   Each of the 34 residual panel-pair tests is necessary
-- statement:
--   For each displayed pair there is an explicit fourteen-word profile admitted by the other 33 pairs and rejected by the removed pair. The profile has no realizing residual row.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_88.hex_63.Def_sudoku16_xor_weight55_residual_panel_pairs

theorem sudoku16_xor_weight55_residual_pair_tests_irredundant : ∀ e : Fin 34, ∃ x : ExteriorPairJoin.Profile, (∀ f, f ≠ e → ExteriorPairJoin.PairOK x f) ∧ ¬ ExteriorPairJoin.PairOK x e ∧ ¬ ExteriorPairJoin.Occurs x := by sorry
