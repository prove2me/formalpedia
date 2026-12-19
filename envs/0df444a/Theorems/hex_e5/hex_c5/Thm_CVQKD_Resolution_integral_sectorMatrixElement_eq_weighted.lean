-- Prove2me | Theorems.hex_e5.hex_c5.Thm_CVQKD_Resolution_integral_sectorMatrixElement_eq_weighted
-- name    : CVQKD.Resolution.integral_sectorMatrixElement_eq_weighted
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:36.589871+00:00
-- url     : https://prove2.me/theorems/e5c50256-e6c1-51f9-a516-d269f1591b64
-- title:
--   integral sector Matrix Element eq weighted (Resolution.Integrability)
-- statement:
--   In the `CVQKD.Resolution.Integrability` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.integral_sectorMatrixElement_eq_weighted`) establishes the following result: Exact conversion to ordinary real/imaginary Lebesgue integration with weight `D^(n-4)`.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.integral_sectorMatrixElement_eq_weighted` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.integral_sectorMatrixElement_eq_weighted {n : ℕ} (hn : 4 ≤ n) (k l : ℕ) (u v : PhysicalSpace n) : (∫ A, sectorMatrixElement n k l u v A ∂manuscriptMeasure n) = ∫ A in matrixBall, (Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)) • rawSectorMatrixElement n k l u v A`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Integrability.lean#L111-L126

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.integral_sectorMatrixElement_eq_weighted {n : ℕ} (hn : 4 ≤ n)
    (k l : ℕ) (u v : PhysicalSpace n) :
    (∫ A, sectorMatrixElement n k l u v A ∂manuscriptMeasure n) =
      ∫ A in matrixBall,
        (Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)) •
          rawSectorMatrixElement n k l u v A := by sorry
