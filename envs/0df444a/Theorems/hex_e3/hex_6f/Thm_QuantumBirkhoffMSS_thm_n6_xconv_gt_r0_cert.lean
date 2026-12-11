-- Prove2me | Theorems.hex_e3.hex_6f.Thm_QuantumBirkhoffMSS_thm_n6_xconv_gt_r0_cert
-- name    : QuantumBirkhoffMSS.thm_n6_xconv_gt_r0_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:36:07.441938+00:00
-- url     : https://prove2.me/theorems/e36f8845-555a-54e5-adb8-dbfdc53722ae
-- title:
--   Thm n6 xconv gt r0 cert: Theorem 4.4: Exact Z[sqrt(19)] certificate that x_conv(I_6) = (4+sqrt(19))/3 > r_0(6,6)
-- statement:
--   Theorem 4.4: Exact Z[sqrt(19)] certificate that x_conv(I_6) = (4+sqrt(19))/3 > r_0(6,6).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumBirkhoffMSS.thm_n6_xconv_gt_r0_cert` from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L638-L647

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_n6_xconv_gt_r0_cert :
    let u : Int × Int := (8, 2)
    isPosZSqrt 19 (evalPolyZSqrt 19 [1, -36, 450, -2400, 5400, -4320, 720] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [6, -180, 1800, -7200, 10800, -4320] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [30, -720, 5400, -14400, 10800] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [120, -2160, 10800, -14400] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [360, -4320, 10800] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [720, -4320] u) = true := by sorry
