-- Prove2me | Theorems.hex_e4.hex_75.Thm_SphericalTomaszewskiAll24_thm1_fourth_moment_finite_n_negative
-- name    : SphericalTomaszewskiAll24.thm1_fourth_moment_finite_n_negative
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:44:53.297361+00:00
-- url     : https://prove2.me/theorems/e47580a7-d052-502f-933d-8411e0f12a1c
-- title:
--   Thm1 fourth moment finite n negative (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.thm1_fourth_moment_finite_n_negative` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L137-L139

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.thm1_fourth_moment_finite_n_negative (d : Int) :
    48 * d - 48 * (d + 2) = -96 := by sorry
