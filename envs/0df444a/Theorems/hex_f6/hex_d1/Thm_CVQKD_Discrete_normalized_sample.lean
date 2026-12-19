-- Prove2me | Theorems.hex_f6.hex_d1.Thm_CVQKD_Discrete_normalized_sample
-- name    : CVQKD.Discrete.normalized_sample
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:54.879725+00:00
-- url     : https://prove2.me/theorems/f6d13231-b2d0-5d78-9ac4-73bae867a871
-- title:
--   normalized sample (Discrete.Gaussian.Connection)
-- statement:
--   In the `CVQKD.Discrete.Gaussian.Connection` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.normalized_sample`) establishes the following result: The factor removed for normalization is the true Bob density with the π convention restored. It is independent of the recovery flag.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 14 definition bundles and 6 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.normalized_sample` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.normalized_sample (L : Levels m →L[ℂ] Levels m) (Λ : ParameterMatrix) (U : ModeUnitary n) (r : Words n m) (y : Outcome n) : bobAmplitude n Λ (outcomeAction n U y) (star (secondQuantizationEquiv U (aliceSample L r))) = ((Real.sqrt (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y))⁻¹ : ℂ) • sampleVector L U (componentVector n Λ) r y`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Connection.lean#L53-L61

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
open CVQKD.Invariant
variable {n m : ℕ}

theorem CVQKD.Discrete.normalized_sample (L : Levels m →L[ℂ] Levels m) (Λ : ParameterMatrix)
    (U : ModeUnitary n) (r : Words n m) (y : Outcome n) :
    bobAmplitude n Λ (outcomeAction n U y) (star (secondQuantizationEquiv U (aliceSample L r))) =
      ((Real.sqrt (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y))⁻¹ : ℂ) •
        sampleVector L U (componentVector n Λ) r y := by sorry
