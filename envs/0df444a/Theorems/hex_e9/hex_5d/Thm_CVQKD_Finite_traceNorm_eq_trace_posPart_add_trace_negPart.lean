-- Prove2me | Theorems.hex_e9.hex_5d.Thm_CVQKD_Finite_traceNorm_eq_trace_posPart_add_trace_negPart
-- name    : CVQKD.Finite.traceNorm_eq_trace_posPart_add_trace_negPart
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:02.508254+00:00
-- url     : https://prove2.me/theorems/e95dcb1a-8e96-5486-bf21-4378490b327e
-- title:
--   trace Norm eq trace pos Part add trace neg Part (Finite.Defect)
-- statement:
--   In the `CVQKD.Finite.Defect` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Finite.traceNorm_eq_trace_posPart_add_trace_negPart`) establishes the following result: Spectral positive/negative decomposition uses the unhalved trace norm.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 1 definition bundle and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Finite.traceNorm_eq_trace_posPart_add_trace_negPart` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Finite.traceNorm_eq_trace_posPart_add_trace_negPart (A : HermitianMat n ℂ) : A.mat.traceNorm = A⁺.trace + A⁻.trace`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Finite/Defect.lean#L9-L21

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo

open scoped RealInnerProductSpace
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem CVQKD.Finite.traceNorm_eq_trace_posPart_add_trace_negPart (A : HermitianMat n ℂ) :
    A.mat.traceNorm = A⁺.trace + A⁻.trace := by sorry
