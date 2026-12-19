-- Prove2me | Theorems.hex_fe.hex_94.Thm_CVQKD_Parallel_Extraction_compression_trace_le
-- name    : CVQKD.Parallel.Extraction.compression_trace_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:42.534308+00:00
-- url     : https://prove2.me/theorems/fe9465ef-85e5-5203-aff9-d4caebc27949
-- title:
--   compression trace le (Parallel.Extraction.Compression)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Compression` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.compression_trace_le`) establishes the following result: Compression does not increase the positive trace.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.compression_trace_le` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.compression_trace_le {m : ℕ} (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E) {T : HermitianTC E} (hT : Positive T) : realTrace (sandwichMap U.toContinuousLinearMap.adjoint T) ≤ realTrace T`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Compression.lean#L104-L112

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section
/-! Common finite compressions in the genuine trace norm. Limits are taken
at already-existing operators; no completeness of HermitianTC is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype J]

theorem CVQKD.Parallel.Extraction.compression_trace_le {m : ℕ} (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E)
    {T : HermitianTC E} (hT : Positive T) :
    realTrace (sandwichMap U.toContinuousLinearMap.adjoint T) ≤ realTrace T := by sorry
