-- Prove2me | Theorems.hex_e3.hex_e5.Thm_LiebMarcus_thm_q4_real_pair_raw_matrix_5x5
-- name    : LiebMarcus.thm_q4_real_pair_raw_matrix_5x5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:37:17.238854+00:00
-- url     : https://prove2.me/theorems/e3e5d45d-1a2b-5567-8805-43767a50c121
-- title:
--   Thm q4 real pair raw matrix 5x5: Exact raw 5x5 matrix permanent verification of H_pair^(2)(t = 4/25) (scaled by 25):
-- statement:
--   Exact raw 5x5 matrix permanent verification of H_pair^(2)(t = 4/25) (scaled by 25):
--       Delta / ||b||_2^4 = 537/625 < 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_q4_real_pair_raw_matrix_5x5` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L935-L951

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_q4_real_pair_raw_matrix_5x5 :
    let H : List (List Int) :=
      [ [ 25,  10, -10,  10, -10],
        [ 10,  25,  17,   4,  -4],
        [-10,  17,  25,  -4,   4],
        [ 10,   4,  -4,  25,  17],
        [-10,  -4,   4,  17,  25] ]
    let C : List (List Int) :=
      [ [ 25,  17,   4,  -4],
        [ 17,  25,  -4,   4],
        [  4,  -4,  25,  17],
        [ -4,   4,  17,  25] ]
    let delta := permInt H - 25 * permInt C
    delta = 3436800 ∧ 3436800 * 625 = 537 * 4000000 ∧ 537 < 625 := by sorry
