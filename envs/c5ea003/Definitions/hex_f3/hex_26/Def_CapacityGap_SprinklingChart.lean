-- Prove2me | Definitions.hex_f3.hex_26.Def_CapacityGap_SprinklingChart
-- name    : CapacityGap_SprinklingChart
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:10:51.694916+00:00
-- url     : https://prove2.me/theorems/f326b182-a9ac-51e9-a21e-7825b52040dc
-- title:
--   The physical sprinkling interface for a single chart and all of its tensor powers
-- statement:
--   The physical sprinkling interface for a single chart and all of its tensor powers.
--
--   The fixed symplectic representation supplies the channel's physical displacements.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SprinklingChart.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_12.hex_44.Def_CapacityGap_BlockCoordinates
import Definitions.hex_2e.hex_5b.Def_CapacityGap_DualMask
import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The physical sprinkling interface for a single chart and all of its tensor powers. -/
noncomputable section
namespace Nonadditivity.SprinklingChart
open CoreTensor DualMask BlockCoordinates
open scoped Classical Matrix
variable {p m : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (h₂ : (2:ZMod p)≠0) (X : Representation B d)
    (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)

/-- The fixed symplectic representation supplies the channel's physical displacements. -/
def system : PhysicalSprinkling.System p m d where
  U := displacement B ha hn X
  W := X.W
  card := by simpa only [pow_two] using hd
  orth v w := by simpa only [eq_comm] using WeylBasis.orthogonal B X.W ha X.mul X.adjoint X.trace v w
  conj := conjugation B ha hn h₂ X
  mul y z := by
    let e := dual B hn
    refine ⟨ZMod.stdAddChar (B (-e y) (-e z)/2),?_,?_⟩
    · simp [ZMod.stdAddChar_apply,Complex.normSq_eq_norm_sq]
    · change X.W (-e y)*X.W (-e z)=_ • X.W (-e (y+z))
      simpa only [map_add,neg_add] using X.mul (-e y) (-e z)



theorem dot_blocks (n : ℕ) (y v : Fin (n*m) → ZMod p) :
    ∑ k, y k*v k = ∑ i, ∑ j, blocks n m y i j * blocks n m v i j := by
  calc
    _ = ∑ k : Fin n × Fin m, y (finProdFinEquiv k) * v (finProdFinEquiv k) :=
      (finProdFinEquiv.sum_comp (fun k => y k*v k)).symm
    _ = _ := Fintype.sum_prod_type _





end Nonadditivity.SprinklingChart


