-- Prove2me | Definitions.hex_56.hex_82.Def_CapacityGap_BlockGeometry
-- name    : CapacityGap_BlockGeometry
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:55.224112+00:00
-- url     : https://prove2.me/theorems/5682f130-31f8-5ae3-91aa-1da0a1abd881
-- title:
--   Coordinate subspaces, annihilators and completed cores for repeated uses of a fixed form
-- statement:
--   Coordinate subspaces, annihilators and completed cores for repeated uses of a fixed form.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BlockGeometry.lean

import Definitions.hex_12.hex_44.Def_CapacityGap_BlockCoordinates
import Definitions.hex_2e.hex_5b.Def_CapacityGap_DualMask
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
noncomputable section
namespace Nonadditivity.BlockGeometry
open Finset BlockCoordinates
open scoped Classical Matrix
variable {p n m : ℕ} [Fact p.Prime]
local notation "E" => Fin m → ZMod p
local notation "F" => Fin (n*m) → ZMod p

def lift (S : Fin n → Submodule (ZMod p) E) : Submodule (ZMod p) F :=
  (Submodule.pi Set.univ S).comap (blocks (p:=p) n m).toLinearMap

theorem mem_lift (S : Fin n → Submodule (ZMod p) E) (x : F) :
    x ∈ lift S ↔ ∀ j, blocks n m x j ∈ S j := by simp [lift,Submodule.mem_pi]

def single (j : Fin n) (v : E) : F := (blocks n m).symm (Pi.single j v)

theorem single_mem (S : Fin n → Submodule (ZMod p) E) (j : Fin n) {v : E} (hv : v ∈ S j) :
    single j v ∈ lift S := by
  apply (mem_lift _ _).mpr
  intro i
  by_cases h : i=j
  · subst i; simpa [single] using hv
  · simp [single,h]













def join (b : Fin n → Fin m → Bool) (k : Fin (n*m)) : Bool :=
  b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2



end Nonadditivity.BlockGeometry


