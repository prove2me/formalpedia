-- Prove2me | Theorems.hex_de.hex_17.Thm_Matrix_traceNorm_Hermitian_eq_sum_abs_eigenvalues
-- name    : Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:55.201626+00:00
-- url     : https://prove2.me/theorems/de17845f-ab69-5317-bc21-058edad8bfeb
-- title:
--   trace Norm Hermitian eq sum abs eigenvalues (Compat.QuantumInfo)
-- statement:
--   In the `CVQKD.Compat.QuantumInfo` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues`) establishes the following result: For a Hermitian matrix, `traceNorm` is the sum of absolute eigenvalues.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) : A.traceNorm = ∑ i, |hA.eigenvalues i|`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Compat/QuantumInfo.lean#L541-L570

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo

noncomputable section
/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix
/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/
/-! ### 2. Partial traces and rank-one PSD matrices -/
/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/
/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/
/-! ### 5. Matrix trace norm and polar-decomposition / Cauchy-Schwarz inequalities -/
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.traceNorm = ∑ i, |hA.eigenvalues i| := by sorry
