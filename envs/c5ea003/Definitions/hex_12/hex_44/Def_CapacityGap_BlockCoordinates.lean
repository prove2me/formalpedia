-- Prove2me | Definitions.hex_12.hex_44.Def_CapacityGap_BlockCoordinates
-- name    : CapacityGap_BlockCoordinates
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:12.824798+00:00
-- url     : https://prove2.me/theorems/1244eb88-3b40-5b06-9a15-2fbcad835303
-- title:
--   Tensor-power Weyl charts in the finite coordinate format of the masked Kraus channel
-- statement:
--   Tensor-power Weyl charts in the finite coordinate format of the masked Kraus channel.
--
--   Flatten block number followed by coordinate number using the canonical finite product.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BlockCoordinates.lean

import Definitions.hex_29.hex_08.Def_CapacityGap_BlockWeyl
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

/-! Tensor-power Weyl charts in the finite coordinate format of the masked Kraus channel. -/
noncomputable section
namespace Nonadditivity.BlockCoordinates
open CoreTensor
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]

/-- Flatten block number followed by coordinate number using the canonical finite product. -/
def blocks (n m : ℕ) : (Fin (n*m) → ZMod p) ≃ₗ[ZMod p] (Fin n → Fin m → ZMod p) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x k := x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := funext (fun k => congrArg x (finProdFinEquiv.apply_symm_apply k))
  right_inv x := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl



 









omit [DecidableEq d] in
theorem cardinality (n : ℕ) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d) :
    Fintype.card (Fin (n*m) → ZMod p) = Fintype.card (Fin n → d)*Fintype.card (Fin n → d) :=
  (Fintype.card_congr (blocks (p:=p) n m).toEquiv).trans (BlockWeyl.cardinality n hd)

end Nonadditivity.BlockCoordinates


