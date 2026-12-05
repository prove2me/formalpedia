-- Prove2me | solution 1 for Nonadditivity.BlockCompletion.cardinality
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:11:01.291503+00:00
-- url     : https://prove2.me/submissions/5a69eea3-d3b4-453e-b4bc-6a60784d3703

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_12.hex_d9.Def_CapacityGap_ChartTransport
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
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_5a.hex_e2.Thm_Nonadditivity_BlockGeometry_mem_retained

/-! One fixed one-block completion rule gives bounded physical cores over every blocklength. -/

open Nonadditivity
open Finset BlockGeometry BlockCoordinates PhysicalSprinkling
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime]

theorem solution (b : Fin m → Bool) :
    Fintype.card (DualMask.retained (p:=p) b)=p^(sites b).card := by
  let e : DualMask.retained (p:=p) b ≃ ((sites b) → ZMod p) :=
    { toFun := fun x i => x.val i.val
      invFun := fun f => ⟨fun i => if h : i∈sites b then f ⟨i,h⟩ else 0,
        (mem_retained _ _).mpr (by intro i hi; simp [sites,hi])⟩
      left_inv := by
        intro x
        apply Subtype.ext; funext i
        by_cases h : i∈sites b
        · simp [h]
        · have hi : b i=false := by simpa [sites] using h
          simp [h,(mem_retained _ _).mp x.property i hi]
      right_inv := by intro f; funext i; simp [i.property] }
  simpa using Fintype.card_congr e
