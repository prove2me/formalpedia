-- Prove2me | Theorems.hex_e6.hex_9f.Thm_CVQKD_Security_withAbort_trace
-- name    : CVQKD.Security.withAbort_trace
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:48.533498+00:00
-- url     : https://prove2.me/theorems/e69f0abf-0ce3-52b1-9854-3c7974a2a6fb
-- title:
--   with Abort trace (Security.OutputProperties)
-- statement:
--   In the `CVQKD.Security.OutputProperties` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Security.withAbort_trace`) establishes the formalized property **with Abort trace** within the composable trace-distance security definitions and flagged real/ideal output states framework.
--
--   Module context: Positivity, actual retained marginals and exact total mass for the literal joint-key/abort state. These establish that the distance endpoint compares physical subnormalised states and that no abort mass is silently discarded.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.withAbort_trace` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Security.withAbort_trace {A J : Type*} [Fintype A] [Fintype J] (abort : A → HermitianTC E) (accepted : J → HermitianTC E) : realTrace (withAbort abort accepted) = (∑ a, realTrace (abort a)) + realTrace (diagonalAssembly accepted)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/OutputProperties.lean#L78-L84

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section
/-! Positivity, actual retained marginals and exact total mass for the literal
joint-key/abort state. These establish that the distance endpoint compares
physical subnormalised states and that no abort mass is silently discarded. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]

theorem CVQKD.Security.withAbort_trace {A J : Type*} [Fintype A] [Fintype J]
    (abort : A → HermitianTC E) (accepted : J → HermitianTC E) :
    realTrace (withAbort abort accepted) =
      (∑ a, realTrace (abort a)) + realTrace (diagonalAssembly accepted) := by sorry
