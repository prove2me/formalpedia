-- Prove2me | Theorems.hex_f3.hex_82.Thm_CVQKD_Parallel_SourceReplacement_densityIntegral_transport
-- name    : CVQKD.Parallel.SourceReplacement.densityIntegral_transport
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:08.380534+00:00
-- url     : https://prove2.me/theorems/f3820b21-54ee-5b7c-a48a-7d010595adfd
-- title:
--   density Integral transport (Parallel.SourceReplacement.Coordinates)
-- statement:
--   In the `CVQKD.Parallel.SourceReplacement.Coordinates` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.SourceReplacement.densityIntegral_transport`) establishes the following result: The project's ambient positive density integral obeys the same exact coordinate change. The applications below separately establish integrability.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 11 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.SourceReplacement.densityIntegral_transport` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.SourceReplacement.densityIntegral_transport (e : X ≃ᵐ Y) (μ : Measure X) (ν : Measure Y) {c : ℝ} (hc : 0 < c) (he : Measure.map e μ = ENNReal.ofReal c⁻¹ • ν) (f : Y → HermitianTC E) : densityIntegral (fun x => c • f (e x)) μ = densityIntegral f ν`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/SourceReplacement/Coordinates.lean#L52-L64

import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_d7.hex_bb.Def_CVQKD_Parallel_SourceReplacement_Coordinates
import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_27.hex_78.Def_CVQKD_Parallel_SourceReplacement_Law_GaussExt
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_7d.hex_7e.Def_CVQKD_Parallel_SourceReplacement_Regrouping_GaussExt
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

noncomputable section
/-! Equality of complete classical/Eve outputs when PM is sampled in its native
modulation coordinates, including arbitrary common measurable event processing. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem CVQKD.Parallel.SourceReplacement.densityIntegral_transport (e : X ≃ᵐ Y) (μ : Measure X) (ν : Measure Y)
    {c : ℝ} (hc : 0 < c) (he : Measure.map e μ = ENNReal.ofReal c⁻¹ • ν)
    (f : Y → HermitianTC E) :
    densityIntegral (fun x => c • f (e x)) μ = densityIntegral f ν := by sorry
