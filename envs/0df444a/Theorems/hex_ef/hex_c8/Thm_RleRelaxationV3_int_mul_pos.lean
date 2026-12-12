-- Prove2me | Theorems.hex_ef.hex_c8.Thm_RleRelaxationV3_int_mul_pos
-- name    : RleRelaxationV3.int_mul_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:52:46.796503+00:00
-- url     : https://prove2.me/theorems/efc8e4e4-20f0-5063-82a2-3e56fdc445eb
-- title:
--   Int mul pos (ARR-2026-3RH54K4NC58MRSX3)
-- statement:
--   Formalized theorem `RleRelaxationV3.int_mul_pos` from **Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Measurement Channels** (`ARR-2026-3RH54K4NC58MRSX3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L76-L76

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by sorry
