-- Prove2me | Theorems.hex_43.hex_80.Thm_Nonadditivity_SMUniformRows_query_depth
-- name    : Nonadditivity.SMUniformRows.query_depth
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:51.363819+00:00
-- url     : https://prove2.me/theorems/43807843-479d-5742-9f77-30554ee9ae3c
-- title:
--   The integer logarithm is the floor used in Step 2
-- statement:
--   The integer logarithm is the floor used in Step 2. At every preceding
--   depth, the list budget times the number of possible prefixes is at most M/p.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMUniformRowsDepth.lean#L8-L35

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_c6.hex_d7.Def_CapacityGap_SMUniformRowsSampling
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Number of independent queries for a uniform word set, including the
case in which its size is below the list-recovery threshold. -/

open Nonadditivity
open Nonadditivity.SMUniformRows

theorem Nonadditivity.SMUniformRows.query_depth {p B M b : ℕ} (hp : 1 < p) (hB : 0 < B) (hM : 0 < M)
    (hwords : M ≤ p ^ b) :
    ∃ ℓ ≤ b, Real.log M - Real.log (B:ℝ) - Real.log p ≤ ℓ * Real.log p ∧
      ∀ j < ℓ, p^j * B * p ≤ M := by sorry
