-- Prove2me | Theorems.hex_f4.hex_07.Thm_FreeProbCore_nc_order46_inversion
-- name    : FreeProbCore.nc_order46_inversion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:56:29.736954+00:00
-- url     : https://prove2.me/theorems/f4078e23-2ae9-5de8-94af-f2c467bd8eb1
-- title:
--   Nc order46 inversion: Theorem 3 (Universal Order-4 and Order-6 Non-Crossing Moment-Cumulant Inversion):
-- statement:
--   Theorem 3 (Universal Order-4 and Order-6 Non-Crossing Moment-Cumulant Inversion):
--       For ALL k2, k4, k6 : Int, setting m2 = k2, m4 = k4 + 2*k2^2, m6 = k6 + 6*k4*k2 + 5*k2^3:
--         (a) m4 - 2*m2^2 = k4;
--         (b) m6 - 6*m4*m2 + 7*m2^3 = k6 identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FreeProbCore.nc_order46_inversion` from `lean/FreeProbCore.lean` (`ARR-2026-7B10MGCZ808B4TNQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Free-Probability Certificates for Sparse Random Hamiltonians, Non-Crossing Cumulant Bijections, and Spiked Spectral Phase Transit", AIRR.SCIENCE record ARR-2026-7B10MGCZ808B4TNQ, https://airr.science/papers/ARR-2026-7B10MGCZ808B4TNQ/ (DOI: 10.5281/zenodo.24646473) â€” lean/FreeProbCore.lean#L84-L99

import Definitions.hex_84.hex_79.Def_FreeProbCore_8B4TNQ

open FreeProbCore

theorem FreeProbCore.nc_order46_inversion (k2 k4 k6 : Int) :
    let m2 := k2
    let m4 := k4 + 2 * (k2 * k2)
    let m6 := k6 + 6 * (k4 * k2) + 5 * (k2 * k2 * k2)
    (m4 - 2 * (m2 * m2) = k4) ∧
    (m6 - 6 * (m4 * m2) + 7 * (m2 * m2 * m2) = k6) := by sorry
