-- Prove2me | solution 1 for Nonadditivity.BlockGeometry.sup_lift
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:05:43.999434+00:00
-- url     : https://prove2.me/submissions/a88f4f25-4c17-4695-bbfd-20a1cc42a902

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

theorem solution (S T : Fin n → Submodule (ZMod p) E) :
    lift S ⊔ lift T = lift (fun i => S i ⊔ T i) := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    apply (mem_lift _ _).mpr
    intro i
    exact Submodule.mem_sup.mpr ⟨_,(mem_lift S _).mp hy i,_,(mem_lift T _).mp hz i,rfl⟩
  · intro h
    have hh (i : Fin n) := Submodule.mem_sup.mp ((mem_lift _ _).mp h i)
    choose y hy z hz hsum using hh
    refine Submodule.mem_sup.mpr ⟨(blocks n m).symm y,(mem_lift _ _).mpr (by simpa using hy),
      (blocks n m).symm z,(mem_lift _ _).mpr (by simpa using hz),?_⟩
    apply (blocks (p:=p) n m).injective
    simpa [map_add] using funext hsum
