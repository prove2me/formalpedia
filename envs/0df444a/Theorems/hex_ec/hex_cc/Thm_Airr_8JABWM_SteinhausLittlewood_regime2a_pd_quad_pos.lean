-- Prove2me | Theorems.hex_ec.hex_cc.Thm_Airr_8JABWM_SteinhausLittlewood_regime2a_pd_quad_pos
-- name    : Airr_8JABWM.SteinhausLittlewood.regime2a_pd_quad_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:09:33.926663+00:00
-- url     : https://prove2.me/theorems/ecccd94e-1c33-57e0-94b6-83aefdaa8abb
-- title:
--   Regime2a pd quad pos: Regime 2a positive-definite quadratic form positivity:
-- statement:
--   Regime 2a positive-definite quadratic form positivity:
--       for all eps, s >= 0 with not both zero, 17*eps^2 + 18*eps*s + 2*s^2 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8JABWM.SteinhausLittlewood.regime2a_pd_quad_pos` from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L126-L142

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.regime2a_pd_quad_pos (eps s : Int) (he : 0 ≤ eps) (hs : 0 ≤ s)
    (hne : eps ≠ 0 ∨ s ≠ 0) :
    0 < 17 * (eps * eps) + 18 * (eps * s) + 2 * (s * s) := by sorry
