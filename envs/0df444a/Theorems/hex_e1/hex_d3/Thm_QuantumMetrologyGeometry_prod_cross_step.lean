-- Prove2me | Theorems.hex_e1.hex_d3.Thm_QuantumMetrologyGeometry_prod_cross_step
-- name    : QuantumMetrologyGeometry.prod_cross_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:24:20.811288+00:00
-- url     : https://prove2.me/theorems/e1d3cf31-f4e0-50fa-9a6e-3670f7f1ee72
-- title:
--   Prod cross step (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.prod_cross_step` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L183-L221

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.prod_cross_step (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : c * c ≤ a * b) :
    ∀ l : List (Int × Int), allPairsProdGe c l →
      2 * (Int.ofNat l.length) * (c * c) ≤ a * sumSnd l + b * sumFst l := by sorry
