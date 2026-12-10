-- Prove2me | Theorems.hex_ed.hex_d4.Thm_GaussianEllipticWickTuran_motzkin_straus_factor_cancellation
-- name    : GaussianEllipticWickTuran.motzkin_straus_factor_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:55:36.544787+00:00
-- url     : https://prove2.me/theorems/edd49ba5-dc70-5463-b742-ff120f4e30e8
-- title:
--   Motzkin straus factor cancellation: Exact algebraic cancellation identity in the all-r Motzkin-Straus reduction:
-- statement:
--   Exact algebraic cancellation identity in the all-r Motzkin-Straus reduction:
--       (1 / (r - 1)) * (1 - 1/r) = 1 / r, cleared of denominators as r * (r - 1) = (r - 1) * r.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GaussianEllipticWickTuran.motzkin_straus_factor_cancellation` from `src/lean/GaussianEllipticWickTuran.lean` (`ARR-2026-56NFH7FJ7E9NCB4D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gaussian-Kernel Motzkin-Straus Theory: Critical Elliptic Theta(1/r) Spectral Turan Ceilings, Unified Division-Algebra Hypergeometric Wick Laws for All Ranks k, ", AIRR.SCIENCE record ARR-2026-56NFH7FJ7E9NCB4D, https://airr.science/papers/ARR-2026-56NFH7FJ7E9NCB4D/ — src/lean/GaussianEllipticWickTuran.lean#L105-L108

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem GaussianEllipticWickTuran.motzkin_straus_factor_cancellation (r : Int) :
    r * (r - 1) = (r - 1) * r := by sorry
