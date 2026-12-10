-- Prove2me | Theorems.hex_fd.hex_1f.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_comm
-- name    : Airr_9SNABH.GaussianSteeringMultimode.RatQ.add_comm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:14:00.633761+00:00
-- url     : https://prove2.me/theorems/fd1ff7a1-f190-5b41-b2a4-4f9f086a229d
-- title:
--   Add comm (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.RatQ.add_comm` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L138-L141

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.RatQ.add_comm (a b : RatQ) : a + b ≈ b + a := by sorry
