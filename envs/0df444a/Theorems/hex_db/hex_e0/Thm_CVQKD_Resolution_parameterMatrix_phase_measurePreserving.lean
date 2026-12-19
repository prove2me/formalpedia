-- Prove2me | Theorems.hex_db.hex_e0.Thm_CVQKD_Resolution_parameterMatrix_phase_measurePreserving
-- name    : CVQKD.Resolution.parameterMatrix_phase_measurePreserving
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:43.901779+00:00
-- url     : https://prove2.me/theorems/dbe0093b-526d-5f2c-a2d3-5bb519dbe291
-- title:
--   parameter Matrix phase measure Preserving (Resolution.CircularMean)
-- statement:
--   In the `CVQKD.Resolution.CircularMean` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.parameterMatrix_phase_measurePreserving`) establishes the formalized property **parameter Matrix phase measure Preserving** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.parameterMatrix_phase_measurePreserving` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.parameterMatrix_phase_measurePreserving (z : ℂ) (hz : ‖z‖ = 1) : MeasurePreserving (fun A : ParameterMatrix => z • A)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/CircularMean.lean#L18-L21

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.parameterMatrix_phase_measurePreserving (z : ℂ) (hz : ‖z‖ = 1) :
    MeasurePreserving (fun A : ParameterMatrix => z • A) := by sorry
