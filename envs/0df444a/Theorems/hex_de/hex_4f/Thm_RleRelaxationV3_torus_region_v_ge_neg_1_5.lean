-- Prove2me | Theorems.hex_de.hex_4f.Thm_RleRelaxationV3_torus_region_v_ge_neg_1_5
-- name    : RleRelaxationV3.torus_region_v_ge_neg_1_5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:54:53.815906+00:00
-- url     : https://prove2.me/theorems/de4f2d40-1528-50ce-a30f-795826ff3165
-- title:
--   Torus region v ge neg 1 5: Theorem 9 (Region IV — `-1/5 <= v <= 1`):
-- statement:
--   Theorem 9 (Region IV — `-1/5 <= v <= 1`):
--       `s2d(v) > 2/25` strictly on `[-1/5, 1]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RleRelaxationV3.torus_region_v_ge_neg_1_5` from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L261-L281

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.torus_region_v_ge_neg_1_5 (v : Q) (hv0 : qLe ⟨-1, 5, by decide⟩ v) (hv1 : qLe v qOne) :
    qLt ⟨2, 25, by decide⟩ (s2dPoly v) := by sorry
