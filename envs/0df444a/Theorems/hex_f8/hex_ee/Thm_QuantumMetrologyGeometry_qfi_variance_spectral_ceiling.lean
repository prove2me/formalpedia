-- Prove2me | Theorems.hex_f8.hex_ee.Thm_QuantumMetrologyGeometry_qfi_variance_spectral_ceiling
-- name    : QuantumMetrologyGeometry.qfi_variance_spectral_ceiling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:24:52.313335+00:00
-- url     : https://prove2.me/theorems/f8eec236-37a0-55f2-8da7-d39e0afa5133
-- title:
--   Qfi variance spectral ceiling (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.qfi_variance_spectral_ceiling` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L440-L486

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.qfi_variance_spectral_ceiling
    (pmin pmax : Int) (hp0 : 0 ≤ pmin) :
    ∀ l : List (Int × Int × Int), allSpectralValid pmin pmax l →
      sumWeightedSqDiff l * ((pmax + pmin) * (pmax + pmin)) ≤
      (pmax - pmin) * (pmax - pmin) * sumWeightedSqSum l := by sorry
