-- Prove2me | Theorems.hex_f3.hex_4f.Thm_YM219_blocking_dispersion_variances
-- name    : YM219.blocking_dispersion_variances
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:47:46.958709+00:00
-- url     : https://prove2.me/theorems/f34ff4ef-9c07-5f45-a562-653db5b2a30e
-- title:
--   Blocking dispersion variances: Theorem 1: Exact pairwise plaquette-tiling dispersion variances (cleared denominators):
-- statement:
--   Theorem 1: Exact pairwise plaquette-tiling dispersion variances (cleared denominators):
--       D4 Step-1 temp (12*4 + 3*16)/36 = 8/3, D4 Step-1 spat (4*4 + 2*16)/16 = 3,
--       Z4 b=2 unif-7 (6*4 + 15*16)/49 = 264/49, Z4 b=2 6-staple (15*16)/36 = 20/3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM219.blocking_dispersion_variances` from `src/lean/Core.lean` (`ARR-2026-000P1PK6C481HRBN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Non-Abelian Polar-Projection Blocking Maps on Four-Dimensional D4 vs. Z4: Center-Winding M=2 Zero-Phase Dichotomy, O(eps^3) Determinant-Phase Dr", AIRR.SCIENCE record ARR-2026-000P1PK6C481HRBN, https://airr.science/papers/ARR-2026-000P1PK6C481HRBN/ — src/lean/Core.lean#L8-L16

theorem YM219.blocking_dispersion_variances :
    12 * 4 + 3 * 16 = 96 ∧ 96 * 3 = 36 * 8 ∧
    4 * 4 + 2 * 16 = 48 ∧ 48 = 16 * 3 ∧
    6 * 4 + 15 * 16 = 264 ∧
    15 * 16 = 240 ∧ 240 * 3 = 36 * 20 := by sorry
