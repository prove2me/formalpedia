-- Prove2me | Theorems.hex_70.hex_e0.Thm_Nonadditivity_DeterministicEntropy_pairedTensor_norm_le
-- name    : Nonadditivity.DeterministicEntropy.pairedTensor_norm_le
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:15:56.602768+00:00
-- url     : https://prove2.me/theorems/70e0b33c-6992-5c70-9775-5c2d1ed4a2f9
-- title:
--   The Euclidean operator norm is bounded by the product of local norms,
-- statement:
--   The Euclidean operator norm is bounded by the product of local norms,
--   even when the local doubled operators have different eigenbases.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicEntropyMoment.lean#L74-L97

import Definitions.hex_0a.hex_07.Def_CapacityGap_DeterministicEntropyMoment
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two-copy Weyl estimate for a list of different local forms. Each block
has its own Weyl table, and the single input density matrix is arbitrary. -/

open scoped Matrix Kronecker BigOperators ComplexConjugate
open Nonadditivity
open Nonadditivity.DeterministicEntropy

variable {ι V d : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype d]







variable [DecidableEq d]









open scoped Matrix.Norms.L2Operator ComplexOrder

theorem Nonadditivity.DeterministicEntropy.pairedTensor_norm_le (A : ι → Matrix (d × d) (d × d) ℂ)
    (hA : ∀ j, (A j).IsHermitian) : ‖pairedTensor A‖ ≤ ∏ j, ‖A j‖ := by sorry
