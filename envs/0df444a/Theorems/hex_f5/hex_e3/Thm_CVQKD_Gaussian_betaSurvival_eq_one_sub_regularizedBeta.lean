-- Prove2me | Theorems.hex_f5.hex_e3.Thm_CVQKD_Gaussian_betaSurvival_eq_one_sub_regularizedBeta
-- name    : CVQKD.Gaussian.betaSurvival_eq_one_sub_regularizedBeta
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:31.820054+00:00
-- url     : https://prove2.me/theorems/f5e3027c-cf5c-5543-9842-c2f7f90678c2
-- title:
--   beta Survival eq one sub regularized Beta (Gaussian.BetaBinomial)
-- statement:
--   In the `CVQKD.Gaussian.BetaBinomial` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Gaussian.betaSurvival_eq_one_sub_regularizedBeta`) establishes the following result: The survival ratio is literally one minus the regularised incomplete beta integral; interval additivity proves the bridge, including all endpoints.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 1 definition bundle and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Gaussian.betaSurvival_eq_one_sub_regularizedBeta` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Gaussian.betaSurvival_eq_one_sub_regularizedBeta {n : ℕ} (hn : 4 ≤ n) (j : ℕ) (η : ℝ) : betaSurvival n j η = 1 - regularizedBeta n j η`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/BetaBinomial.lean#L200-L211

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial

noncomputable section
open MeasureTheory Set Polynomial
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem CVQKD.Gaussian.betaSurvival_eq_one_sub_regularizedBeta {n : ℕ} (hn : 4 ≤ n)
    (j : ℕ) (η : ℝ) : betaSurvival n j η = 1 - regularizedBeta n j η := by sorry
