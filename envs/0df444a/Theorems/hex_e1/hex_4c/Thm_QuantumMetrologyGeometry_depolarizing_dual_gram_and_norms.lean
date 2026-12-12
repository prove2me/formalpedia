-- Prove2me | Theorems.hex_e1.hex_4c.Thm_QuantumMetrologyGeometry_depolarizing_dual_gram_and_norms
-- name    : QuantumMetrologyGeometry.depolarizing_dual_gram_and_norms
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:23:50.730654+00:00
-- url     : https://prove2.me/theorems/e14ccfdf-4b48-572e-98c3-ab46ff325139
-- title:
--   Depolarizing dual gram and norms (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.depolarizing_dual_gram_and_norms` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L379-L390

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.depolarizing_dual_gram_and_norms (k l s b nk nl : Int) :
    let d := k + l
    let A := b - s + d * k * s
    let B := b - s + d * l * s
    -- (1) ||w_k||^2 = c_p^2 + c_m^2 l^2 = A / (d k) (cleared by d^2 k b)
    (d * d * s + (b - s)) * k + (b - s) * l = d * A ∧
    -- (2) ||w_l||^2 = c_p^2 + c_m^2 k^2 = B / (d l) (cleared by d^2 l b)
    (d * d * s + (b - s)) * l + (b - s) * k = d * B ∧
    -- (3) Exact Gram-matrix dual symmetry (G M_W)_{12} = (G M_W)_{21} (cleared by 2*(nk + nl))
    2 * s * nk - s * (nk + nl) = s * (nk + nl) - 2 * s * nl := by sorry
