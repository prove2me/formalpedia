-- Prove2me | Definitions.hex_da.hex_21.Def_CapacityGap_BellTensor
-- name    : CapacityGap_BellTensor
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:27.076401+00:00
-- url     : https://prove2.me/theorems/da21cf4f-8b01-5b4c-b28a-3f7d45d03cf8
-- title:
--   The tensor product of the two actual flagged Kraus channels after regrouping its output
-- statement:
--   The tensor product of the two actual flagged Kraus channels after regrouping its output.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BellTensor.lean

import Definitions.hex_c2.hex_eb.Def_CapacityGap_BellReadout
import Definitions.hex_8e.hex_82.Def_CapacityGap_TensorFlags
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The tensor product of the two actual flagged Kraus channels after regrouping its output. -/
noncomputable section
namespace Nonadditivity.BellTensor
open Finset Channels
open scoped Classical Matrix Kronecker

variable {d e F S K H : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype F] [DecidableEq F] [Fintype S] [DecidableEq S] [Fintype K] [Fintype H]

def tensorUnitary (U : unitary (Matrix d d ℂ)) (V : unitary (Matrix e e ℂ)) : unitary (Matrix (d×e) (d×e) ℂ) :=
  ⟨(U : Matrix d d ℂ) ⊗ₖ (V : Matrix e e ℂ),by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul]
    change ((star U : Matrix d d ℂ)*(U : Matrix d d ℂ)) ⊗ₖ ((star V : Matrix e e ℂ)*(V : Matrix e e ℂ))=1
    rw [Unitary.coe_star_mul_self,Unitary.coe_star_mul_self,Matrix.one_kronecker_one]⟩



end Nonadditivity.BellTensor


