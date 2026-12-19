-- Prove2me | Theorems.hex_eb.hex_c8.Thm_CVQKD_Resolution_matrixTranspose_volume_preserving
-- name    : CVQKD.Resolution.matrixTranspose_volume_preserving
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:43.49652+00:00
-- url     : https://prove2.me/theorems/ebc87b60-5d34-5bc2-8f76-f003315e97df
-- title:
--   matrix Transpose volume preserving (Resolution.MatrixJacobian)
-- statement:
--   In the `CVQKD.Resolution.MatrixJacobian` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.matrixTranspose_volume_preserving`) establishes the following result: Transposition preserves the actual nested-Pi entry volume. This uses only its real linear involution, not an orthogonal matrix inner-product convention.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.matrixTranspose_volume_preserving` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.matrixTranspose_volume_preserving : MeasurePreserving (fun A : ParameterMatrix => Aᵀ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/MatrixJacobian.lean#L136-L153

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped Kronecker CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.matrixTranspose_volume_preserving :
    MeasurePreserving (fun A : ParameterMatrix => Aᵀ) := by sorry
