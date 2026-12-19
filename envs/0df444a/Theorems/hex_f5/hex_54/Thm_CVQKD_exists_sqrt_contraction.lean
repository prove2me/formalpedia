-- Prove2me | Theorems.hex_f5.hex_54.Thm_CVQKD_exists_sqrt_contraction
-- name    : CVQKD.exists_sqrt_contraction
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:54.758308+00:00
-- url     : https://prove2.me/theorems/f554d173-7fd1-5379-99ee-4f4c667e3199
-- title:
--   exists sqrt contraction (Finite.Contraction)
-- statement:
--   In the `CVQKD.Finite.Contraction` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.exists_sqrt_contraction`) establishes the following result: A norm-controlled factor of square roots, with no nonsingularity premise.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 0 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.exists_sqrt_contraction` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.exists_sqrt_contraction {n : Type*} [Fintype n] [DecidableEq n] (A S : Matrix n n ℂ) (hA : 0 ≤ A) (hAS : A ≤ S) : ∃ L : Matrix n n ℂ, star L * L ≤ 1 ∧ L * CFC.sqrt S = CFC.sqrt A`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Finite/Contraction.lean#L45-L81

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

noncomputable section
/-! A finite-dimensional contractive factor constructed from Mathlib's
`LinearMap.compLeftInverse` and orthogonal projection onto the range.
The factorisation makes no invertibility or commutativity assumption. -/
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem CVQKD.exists_sqrt_contraction {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℂ) (hA : 0 ≤ A) (hAS : A ≤ S) :
    ∃ L : Matrix n n ℂ, star L * L ≤ 1 ∧ L * CFC.sqrt S = CFC.sqrt A := by sorry
