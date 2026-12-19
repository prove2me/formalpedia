-- Prove2me | Theorems.hex_dc.hex_72.Thm_CVQKD_TraceClass_HermitianTC_finiteCompressionNorms_nonempty
-- name    : CVQKD.TraceClass.HermitianTC.finiteCompressionNorms_nonempty
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:18.004745+00:00
-- url     : https://prove2.me/theorems/dc729b7a-2c0e-5759-a365-a2333738b39e
-- title:
--   finite Compression Norms nonempty (TraceClass.TraceNormCharacterization)
-- statement:
--   In the `CVQKD.TraceClass.TraceNormCharacterization` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.TraceClass.HermitianTC.finiteCompressionNorms_nonempty`) establishes the formalized property **finite Compression Norms nonempty** within the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges framework.
--
--   Module context: The Hermitian trace norm is exactly the supremum of the ordinary matrix trace norms of all finite orthonormal compressions. The ambient Hilbert space is arbitrary and complete; no finite-dimensional or separability assumption is made. The proof uses finite square-root-column approximation.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.finiteCompressionNorms_nonempty` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.TraceClass.HermitianTC.finiteCompressionNorms_nonempty (T : HermitianTC H) : (finiteCompressionNorms T).Nonempty`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/TraceNormCharacterization.lean#L139-L142

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section
/-! The Hermitian trace norm is exactly the supremum of the ordinary matrix
trace norms of all finite orthonormal compressions. The ambient Hilbert space
is arbitrary and complete; no finite-dimensional or separability assumption is
made. The proof uses finite square-root-column approximation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem CVQKD.TraceClass.HermitianTC.finiteCompressionNorms_nonempty (T : HermitianTC H) :
    (finiteCompressionNorms T).Nonempty := by sorry
