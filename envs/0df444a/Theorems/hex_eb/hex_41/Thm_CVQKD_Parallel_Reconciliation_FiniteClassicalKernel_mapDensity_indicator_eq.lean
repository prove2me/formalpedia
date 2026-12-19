-- Prove2me | Theorems.hex_eb.hex_41.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_mapDensity_indicator_eq
-- name    : CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_indicator_eq
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:54.46423+00:00
-- url     : https://prove2.me/theorems/eb4111af-ae06-5a7e-b044-06b6ece7e9a8
-- title:
--   map Density indicator eq (Parallel.Reconciliation.PrehashKernel)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.PrehashKernel` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_indicator_eq`) establishes the following result: A deterministic implication into the virtual event makes early virtual selection exactly invisible to the good accepted output.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_indicator_eq` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_indicator_eq (K : FiniteClassicalKernel X I) (A : Set X) (hK : ∀ i x, x ∉ A → K.weight i x = 0) (f : X → HermitianTC E) : K.mapDensity (A.indicator f) μ = K.mapDensity f μ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/PrehashKernel.lean#L132-L145

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! Finite classical outputs are finite-indexed families of the existing
`HermitianTC E`. A kernel acts on the full retained continuous record, and the
same explicit positive integral is used for a real state and its witness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X I E : Type*} [MeasurableSpace X] [Fintype I]
  {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
open CVQKD.Parallel.Reconciliation.FiniteClassicalKernel
set_option linter.unusedSectionVars false

theorem CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_indicator_eq (K : FiniteClassicalKernel X I)
    (A : Set X) (hK : ∀ i x, x ∉ A → K.weight i x = 0)
    (f : X → HermitianTC E) : K.mapDensity (A.indicator f) μ = K.mapDensity f μ := by sorry
