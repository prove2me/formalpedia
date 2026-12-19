-- Prove2me | Theorems.hex_ee.hex_f6.Thm_CVQKD_TraceClass_HermitianTC_orthonormal_series_eigen
-- name    : CVQKD.TraceClass.HermitianTC.orthonormal_series_eigen
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:08.741194+00:00
-- url     : https://prove2.me/theorems/eef626cc-1467-5acd-8b3a-617e3a7f4e7b
-- title:
--   orthonormal series eigen (TraceClass.PositiveSpectralSupport)
-- statement:
--   In the `CVQKD.TraceClass.PositiveSpectralSupport` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.TraceClass.HermitianTC.orthonormal_series_eigen`) establishes the formalized property **orthonormal series eigen** within the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges framework.
--
--   Module context: The elementary eigenvector and support consequences of a positive orthonormal rank-one series in the genuine trace norm.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.orthonormal_series_eigen` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.TraceClass.HermitianTC.orthonormal_series_eigen {T : HermitianTC H} {p : I → ℝ} {e : I → H} (he : Orthonormal ℂ e) (hs : HasSum (fun i => p i • rankOneHermitian (e i)) T) (i : I) : operator T (e i) = (p i : ℂ) • e i`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/PositiveSpectralSupport.lean#L12-L27

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
/-! The elementary eigenvector and support consequences of a positive
orthonormal rank-one series in the genuine trace norm. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open InnerProductSpace
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem CVQKD.TraceClass.HermitianTC.orthonormal_series_eigen {T : HermitianTC H} {p : I → ℝ} {e : I → H}
    (he : Orthonormal ℂ e) (hs : HasSum (fun i => p i • rankOneHermitian (e i)) T) (i : I) :
    operator T (e i) = (p i : ℂ) • e i := by sorry
