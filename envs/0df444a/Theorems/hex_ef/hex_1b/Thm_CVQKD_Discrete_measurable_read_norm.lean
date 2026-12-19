-- Prove2me | Theorems.hex_ef.hex_1b.Thm_CVQKD_Discrete_measurable_read_norm
-- name    : CVQKD.Discrete.measurable_read_norm
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:20.571376+00:00
-- url     : https://prove2.me/theorems/ef1b4440-d308-59d1-aaba-118456f66f46
-- title:
--   measurable read norm (Discrete.Protocol.Readout)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Readout` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.measurable_read_norm`) establishes the formalized property **measurable read norm** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 12 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.measurable_read_norm` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.measurable_read_norm (ψ : Joint n E) : Measurable (fun z => ENNReal.ofReal (‖readout T L z ψ‖ ^ 2))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Readout.lean#L35-L43

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_02.hex_b6.Def_CVQKD_Discrete_Protocol_Attenuation
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)

theorem CVQKD.Discrete.measurable_read_norm (ψ : Joint n E) :
    Measurable (fun z => ENNReal.ofReal (‖readout T L z ψ‖ ^ 2)) := by sorry
