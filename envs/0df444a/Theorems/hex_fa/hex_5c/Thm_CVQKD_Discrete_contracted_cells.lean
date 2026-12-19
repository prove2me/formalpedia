-- Prove2me | Theorems.hex_fa.hex_5c.Thm_CVQKD_Discrete_contracted_cells
-- name    : CVQKD.Discrete.contracted_cells
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:50.713496+00:00
-- url     : https://prove2.me/theorems/fa5ce885-667f-566e-b7e4-19418eda5fac
-- title:
--   contracted cells (Discrete.Contracted.Witness)
-- statement:
--   In the `CVQKD.Discrete.Contracted.Witness` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.contracted_cells`) establishes the formalized property **contracted cells** within the radial-copy contraction operators, radial budgets, and contracted trace-distance bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 16, importing 23 definition bundles and 7 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.contracted_cells` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.contracted_cells [SeparableSpace E] (hn' : 4 ∣ n) (q : Quantization) (hi : Integrable (averagedField T L D U (normalizedMeasure n η) b (G.indicator (contractWave B (filteredWave n R)))) (sampleMeasure n m)) : CellBound hn' q (capped (sampleMeasure n m) (averagedField T L D U (normalizedMeasure n η) b (G.indicator (contractWave B (filteredWave n R))))) (c * filterConstant n L R)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Contracted/Witness.lean#L62-L73

import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_f8.hex_f1.Def_CVQKD_Discrete_Contracted_Pointwise
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_f5.hex_fc.Def_CVQKD_Discrete_Projection_Witness
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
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
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open MeasureTheory.Measure CVQKD.Parallel.Reconciliation
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (D : Instrument (CanonicalCopy n) J E) (U : J → ModeUnitary n)
variable {c : ℝ} (hn : 4 ≤ n) {η δ R : ℝ} (h0 : 0 < η) (h1 : η < 1)
  (hR : 0 < R)
  (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n)
  (hmB : AEStronglyMeasurable B (normalizedMeasure n η)) (hB : ∀ Λ, ‖B Λ‖ ≤ 1)
  {b : ParameterMatrix → ℂ} (hb : MemLp b 2 (normalizedMeasure n η))
  (hc : (∫ x, ‖b x‖^2 ∂normalizedMeasure n η) ≤ c)
  {G : Set ParameterMatrix} (hg : MeasurableSet G)
include hn h0 h1 hmB hB hR hb hc hg

theorem CVQKD.Discrete.contracted_cells [SeparableSpace E] (hn' : 4 ∣ n) (q : Quantization)
    (hi : Integrable (averagedField T L D U (normalizedMeasure n η) b
      (G.indicator (contractWave B (filteredWave n R)))) (sampleMeasure n m)) :
    CellBound hn' q (capped (sampleMeasure n m) (averagedField T L D U
      (normalizedMeasure n η) b (G.indicator (contractWave B (filteredWave n R))))) (c * filterConstant n L R) := by sorry
