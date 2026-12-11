-- Prove2me | Theorems.hex_f2.hex_e1.Thm_SphericalTomaszewskiAll24_cauchy_schwarz_aux
-- name    : SphericalTomaszewskiAll24.cauchy_schwarz_aux
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:46:36.808186+00:00
-- url     : https://prove2.me/theorems/f2e1e5ed-f55e-51a8-ac4b-21a17daa5026
-- title:
--   Cauchy schwarz aux (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.cauchy_schwarz_aux` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L292-L298

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.cauchy_schwarz_aux : ∀ (as bs : List Int), as.length = bs.length →
    dotInt as bs * dotInt as bs ≤ dotInt as as * dotInt bs bs := by sorry
