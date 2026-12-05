-- Prove2me | Definitions.hex_0a.hex_07.Def_CapacityGap_DeterministicEntropyMoment
-- name    : CapacityGap_DeterministicEntropyMoment
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:54:49.703419+00:00
-- url     : https://prove2.me/theorems/0a07dd61-96a9-5346-a44a-2b66163892f3
-- title:
--   The two-copy Weyl estimate for a list of different local forms
-- statement:
--   The two-copy Weyl estimate for a list of different local forms. Each block
--   has its own Weyl table, and the single input density matrix is arbitrary.
--
--   Tensor product of local doubled operators, reordered by the two copies.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicEntropyMoment.lean

import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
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
noncomputable section
open scoped Matrix Kronecker BigOperators ComplexConjugate
namespace Nonadditivity.DeterministicEntropy

variable {ι V d : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype d]

/-- Tensor product of local doubled operators, reordered by the two copies. -/
def pairedTensor (A : ι → Matrix (d × d) (d × d) ℂ) :
    Matrix ((ι → d) × (ι → d)) ((ι → d) × (ι → d)) ℂ :=
  Matrix.of fun x y => ∏ j, A j (x.1 j, x.2 j) (y.1 j, y.2 j)





variable [DecidableEq d]









open scoped Matrix.Norms.L2Operator ComplexOrder







end Nonadditivity.DeterministicEntropy


