-- Prove2me | Theorems.hex_e0.hex_43.Thm_CVQKD_Resolution_measurable_matrix_inverse
-- name    : CVQKD.Resolution.measurable_matrix_inverse
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:55.180346+00:00
-- url     : https://prove2.me/theorems/e043f153-7fb3-5856-ae11-13f1200f740c
-- title:
--   measurable matrix inverse (Resolution.Reproducing)
-- statement:
--   In the `CVQKD.Resolution.Reproducing` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.measurable_matrix_inverse`) establishes the formalized property **measurable matrix inverse** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.measurable_matrix_inverse` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.measurable_matrix_inverse : Measurable (fun X : ParameterMatrix => X⁻¹)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Reproducing.lean#L30-L32

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.Compact

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.measurable_matrix_inverse : Measurable (fun X : ParameterMatrix => X⁻¹) := by sorry
