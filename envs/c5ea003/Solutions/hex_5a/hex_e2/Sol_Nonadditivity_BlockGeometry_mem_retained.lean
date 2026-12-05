-- Prove2me | solution 1 for Nonadditivity.BlockGeometry.mem_retained
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:05:38.122329+00:00
-- url     : https://prove2.me/submissions/5e1f7616-8155-44e8-879a-9553e96d90e3

import Definitions.hex_56.hex_82.Def_CapacityGap_BlockGeometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Coordinate subspaces, annihilators and completed cores for repeated uses of a fixed form. -/

open Nonadditivity
open Nonadditivity.BlockGeometry
open Finset BlockCoordinates
open scoped Classical Matrix
variable {p n m : ℕ} [Fact p.Prime]
local notation "E" => Fin m → ZMod p
local notation "F" => Fin (n*m) → ZMod p

theorem solution {I : Type*} [Fintype I] [DecidableEq I] (b : I → Bool) (v : I → ZMod p) :
    v ∈ DualMask.retained b ↔ ∀ i, b i=false → v i=0 := by
  constructor
  · intro h i hi
    have le : DualMask.retained (p:=p) b ≤ LinearMap.ker (LinearMap.proj i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hne : i≠j := fun e => by have hh := (mem_filter.mp hj).2; simp_all
      simp [LinearMap.mem_ker,Pi.basisFun_apply,hne]
    exact le h
  · intro h
    rw [←(Pi.basisFun (ZMod p) I).sum_repr v]
    apply Submodule.sum_mem
    intro i _
    cases hi : b i with
    | false => simp [h i hi]
    | true => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)
