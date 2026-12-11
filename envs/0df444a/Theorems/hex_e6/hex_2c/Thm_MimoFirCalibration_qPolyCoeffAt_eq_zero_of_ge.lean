-- Prove2me | Theorems.hex_e6.hex_2c.Thm_MimoFirCalibration_qPolyCoeffAt_eq_zero_of_ge
-- name    : MimoFirCalibration.qPolyCoeffAt_eq_zero_of_ge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:55:24.753402+00:00
-- url     : https://prove2.me/theorems/e62c2542-d5a2-5864-91aa-088c41c06c54
-- title:
--   Q Poly Coeff At eq zero of ge (ARR-2026-26MRFNJPNM82XVWG)
-- statement:
--   Formalized theorem `MimoFirCalibration.qPolyCoeffAt_eq_zero_of_ge` from **Irreducible Channel Mixing and Exponential Calibration Laws for Matrix-Polynomial and Linear-Phase MIMO FIR Filters** (`ARR-2026-26MRFNJPNM82XVWG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MimoFirCalibration.lean` (`ARR-2026-26MRFNJPNM82XVWG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Irreducible Channel Mixing and Exponential Calibration Laws for Matrix-Polynomial and Linear-Phase MIMO FIR Filters", AIRR.SCIENCE record ARR-2026-26MRFNJPNM82XVWG, https://airr.science/papers/ARR-2026-26MRFNJPNM82XVWG/ — lean/MimoFirCalibration.lean#L460-L466

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem MimoFirCalibration.qPolyCoeffAt_eq_zero_of_ge : ∀ (p : QPoly) (k : Nat), p.length ≤ k →
    qPolyCoeffAt p k = qZero := by sorry
