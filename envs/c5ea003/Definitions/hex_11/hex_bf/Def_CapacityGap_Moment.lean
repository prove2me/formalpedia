-- Prove2me | Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
-- name    : CapacityGap_Moment
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:54:29.179521+00:00
-- url     : https://prove2.me/theorems/11bfbda2-bdd0-5e93-ae11-a4d46833f1dd
-- title:
--   Two-copy moments for arbitrary block inputs
-- statement:
--   The first identity is the trace calculation in the proof of the uniform Weyl
--   moment estimate. The product identity regroups the two copies coordinatewise.
--   The input can be entangled across the blocks.
--
--   The tensor product of one finite matrix for each block, in the function basis.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Moment.lean

import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_e8.hex_2d.Def_Nonadditivity_EntropyProducts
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

namespace Nonadditivity.AdjointPurity
end Nonadditivity.AdjointPurity

/-! # Two-copy moments for arbitrary block inputs

The first identity is the trace calculation in the proof of the uniform Weyl
moment estimate. The product identity regroups the two copies coordinatewise.
The input can be entangled across the blocks. -/

noncomputable section

open scoped Matrix Kronecker BigOperators ComplexConjugate

namespace Nonadditivity.Moment

variable {V d : Type*} [Fintype V] [Fintype d]





/-- The tensor product of one finite matrix for each block, in the function basis. -/
def blockTensor {ι α : Type*} [Fintype ι] (A : ι → Matrix α α ℂ) :
    Matrix (ι → α) (ι → α) ℂ := Matrix.of fun x y => ∏ j, A j (x j) (y j)



variable {ι : Type*} [Fintype ι] [DecidableEq ι]






section Norm

open scoped Matrix.Norms.L2Operator ComplexOrder

variable [DecidableEq d]















end Norm

end Nonadditivity.Moment


