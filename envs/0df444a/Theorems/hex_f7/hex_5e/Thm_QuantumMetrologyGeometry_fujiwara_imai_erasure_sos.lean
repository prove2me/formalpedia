-- Prove2me | Theorems.hex_f7.hex_5e.Thm_QuantumMetrologyGeometry_fujiwara_imai_erasure_sos
-- name    : QuantumMetrologyGeometry.fujiwara_imai_erasure_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:22:58.196501+00:00
-- url     : https://prove2.me/theorems/f75eb99e-09a8-5ce3-8c7a-a17b4044edcd
-- title:
--   Fujiwara imai erasure sos: ! ### Theorems 11–17: Theorem 4.1 (Exact Non-Asymptotic Finite-N Fujiwara–Imai Laws)
-- statement:
--   ! ### Theorems 11–17: Theorem 4.1 (Exact Non-Asymptotic Finite-N Fujiwara–Imai Laws)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMetrologyGeometry.fujiwara_imai_erasure_sos` from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L260-L269

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.fujiwara_imai_erasure_sos (N a b y yd : Int) :
    let den := b + (N - 1) * a
    let obj_scaled :=
      N * ((b - a) * yd * yd + a * y * y) * b +
      N * (N - 1) * (a * y - (b - a) * yd) * (a * y - (b - a) * yd)
    let opt_scaled := N * N * (b - a) * b * yd * yd
    den * obj_scaled - b * opt_scaled =
      N * a * (den * y - (N - 1) * (b - a) * yd) * (den * y - (N - 1) * (b - a) * yd) := by sorry
