-- Prove2me | Theorems.hex_e7.hex_fb.Thm_CVQKD_Discrete_bobAmplitude_joint
-- name    : CVQKD.Discrete.bobAmplitude_joint
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:26.447835+00:00
-- url     : https://prove2.me/theorems/e7fb767d-aea4-5493-802f-823d5e17615d
-- title:
--   bob Amplitude joint (Discrete.Gaussian.Family)
-- statement:
--   In the `CVQKD.Discrete.Gaussian.Family` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.bobAmplitude_joint`) establishes the formalized property **bob Amplitude joint** within the Gaussian-reference amplitude, disturbance, frame, and recovered-state constructions for discrete modulation framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 8, importing 8 definition bundles and 5 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.bobAmplitude_joint` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.bobAmplitude_joint : AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => bobAmplitude n p.1 p.2) ((normalizedMeasure n η).prod volume)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Family.lean#L44-L81

import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open MeasureTheory.Measure
open CVQKD
open CVQKD.Discrete
variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {S : X → H →L[ℂ] H} {A : X → G →L[ℂ] H}
variable {n : ℕ} (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1

theorem CVQKD.Discrete.bobAmplitude_joint :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => bobAmplitude n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by sorry
