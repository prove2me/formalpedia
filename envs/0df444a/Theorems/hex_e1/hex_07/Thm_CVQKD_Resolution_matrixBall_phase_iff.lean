-- Prove2me | Theorems.hex_e1.hex_07.Thm_CVQKD_Resolution_matrixBall_phase_iff
-- name    : CVQKD.Resolution.matrixBall_phase_iff
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:50.102748+00:00
-- url     : https://prove2.me/theorems/e107feb7-f8a3-50f7-b885-84830f5036a8
-- title:
--   matrix Ball phase iff (Resolution.CircularMean)
-- statement:
--   In the `CVQKD.Resolution.CircularMean` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.matrixBall_phase_iff`) establishes the formalized property **matrix Ball phase iff** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.matrixBall_phase_iff` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.matrixBall_phase_iff (z : ℂ) (hz : ‖z‖ = 1) (A : ParameterMatrix) : z • A ∈ matrixBall ↔ A ∈ matrixBall`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/CircularMean.lean#L38-L40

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

theorem CVQKD.Resolution.matrixBall_phase_iff (z : ℂ) (hz : ‖z‖ = 1) (A : ParameterMatrix) :
    z • A ∈ matrixBall ↔ A ∈ matrixBall := by sorry
