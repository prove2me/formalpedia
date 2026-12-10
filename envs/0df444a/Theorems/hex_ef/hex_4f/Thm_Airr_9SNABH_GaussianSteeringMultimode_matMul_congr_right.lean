-- Prove2me | Theorems.hex_ef.hex_4f.Thm_Airr_9SNABH_GaussianSteeringMultimode_matMul_congr_right
-- name    : Airr_9SNABH.GaussianSteeringMultimode.matMul_congr_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:16:41.049004+00:00
-- url     : https://prove2.me/theorems/ef4f81f0-f4e8-5bf0-8496-7eb306cd0734
-- title:
--   Mat Mul congr right (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.matMul_congr_right` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L398-L400

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.matMul_congr_right {m k n : Nat} (A : MatQ m k) {B C : MatQ k n} (h : B ≈ₘ C) :
    matMul A B ≈ₘ matMul A C := by sorry
