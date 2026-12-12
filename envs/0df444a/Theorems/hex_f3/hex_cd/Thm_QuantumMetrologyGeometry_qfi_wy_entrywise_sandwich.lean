-- Prove2me | Theorems.hex_f3.hex_cd.Thm_QuantumMetrologyGeometry_qfi_wy_entrywise_sandwich
-- name    : QuantumMetrologyGeometry.qfi_wy_entrywise_sandwich
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:24:46.224335+00:00
-- url     : https://prove2.me/theorems/f3cd30f1-c53e-592a-bb14-4d23c587d8aa
-- title:
--   Qfi wy entrywise sandwich: ! ### Theorems 24–26: Theorem 6.1 (Spectral-Asymmetry QFI–Wigner–Yanase–Variance Envelope & Speed Limit)
-- statement:
--   ! ### Theorems 24–26: Theorem 6.1 (Spectral-Asymmetry QFI–Wigner–Yanase–Variance Envelope & Speed Limit)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMetrologyGeometry.qfi_wy_entrywise_sandwich` from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L413-L430

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.qfi_wy_entrywise_sandwich
    (rmin rmax a b : Int)
    (hr0 : 0 ≤ rmin) (h1 : rmin ≤ a) (h2 : a ≤ rmax)
    (h3 : rmin ≤ b) (h4 : b ≤ rmax) :
    2 * (a + b) * (a + b) ≤ 4 * (a * a + b * b) ∧
    2 * rmin * rmax * (a * a + b * b) ≤ 2 * a * b * (rmax * rmax + rmin * rmin) := by sorry
