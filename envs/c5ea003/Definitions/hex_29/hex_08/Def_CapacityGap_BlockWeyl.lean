-- Prove2me | Definitions.hex_29.hex_08.Def_CapacityGap_BlockWeyl
-- name    : CapacityGap_BlockWeyl
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:58:51.686078+00:00
-- url     : https://prove2.me/theorems/29080639-ea49-53e5-8baa-9308138512a5
-- title:
--   The fixed physical Weyl chart on every direct sum of displacement spaces
-- statement:
--   The fixed physical Weyl chart on every direct sum of displacement spaces.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BlockWeyl.lean

import Definitions.hex_a4.hex_8d.Def_CapacityGap_CoreTensor
import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The fixed physical Weyl chart on every direct sum of displacement spaces. -/
noncomputable section
namespace Nonadditivity.BlockWeyl
open Finset CoreTensor
open scoped Classical Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]









variable {p : ℕ} [Fact p.Prime] {E d : Type*} [AddCommGroup E] [Module (ZMod p) E]
  [DecidableEq E] [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
theorem tensor_mul {n : ℕ} (A C : Fin n → Matrix d d ℂ) :
    Moment.blockTensor A * Moment.blockTensor C = Moment.blockTensor (fun i => A i*C i) := by
  ext a b
  simp only [Moment.blockTensor,Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,←Finset.prod_mul_distrib]



omit [AddCommGroup E] [DecidableEq E] [DecidableEq d] in
theorem cardinality [Fintype E] (n : ℕ) (h : Fintype.card E=Fintype.card d*Fintype.card d) :
    Fintype.card (Fin n → E) = Fintype.card (Fin n → d)*Fintype.card (Fin n → d) := by
  simp [h,mul_pow]

end Nonadditivity.BlockWeyl


