-- Prove2me | Theorems.hex_fe.hex_ee.Thm_CVQKD_Resolution_integral_matrixBall_weight_holomorphic
-- name    : CVQKD.Resolution.integral_matrixBall_weight_holomorphic
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:46.729586+00:00
-- url     : https://prove2.me/theorems/feee4142-2287-5acd-b9b0-ffcf18e8c0f1
-- title:
--   integral matrix Ball weight holomorphic (Resolution.CircularMean)
-- statement:
--   In the `CVQKD.Resolution.CircularMean` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.integral_matrixBall_weight_holomorphic`) establishes the following result: Mean value with the actual ordinary-volume determinant weight. The only integrability hypothesis is the one on the displayed integrand; no mean-value identity or measure-preservation premise is assumed.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.integral_matrixBall_weight_holomorphic` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.integral_matrixBall_weight_holomorphic (m : ℕ) (f : ParameterMatrix → ℂ) (hfm : Measurable f) (hfd : DifferentiableOn ℂ f matrixBall) (hfi : IntegrableOn (fun A => normalizingDeterminant A ^ m • f A) matrixBall) : (∫ A in matrixBall, normalizingDeterminant A ^ m • f A) = (∫ A in matrixBall, normalizingDeterminant A ^ m) • f 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/CircularMean.lean#L98-L153

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.integral_matrixBall_weight_holomorphic (m : ℕ) (f : ParameterMatrix → ℂ)
    (hfm : Measurable f) (hfd : DifferentiableOn ℂ f matrixBall)
    (hfi : IntegrableOn (fun A => normalizingDeterminant A ^ m • f A) matrixBall) :
    (∫ A in matrixBall, normalizingDeterminant A ^ m • f A) =
      (∫ A in matrixBall, normalizingDeterminant A ^ m) • f 0 := by sorry
