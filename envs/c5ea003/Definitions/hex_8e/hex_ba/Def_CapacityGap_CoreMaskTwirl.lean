-- Prove2me | Definitions.hex_8e.hex_ba.Def_CapacityGap_CoreMaskTwirl
-- name    : CapacityGap_CoreMaskTwirl
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:58.39623+00:00
-- url     : https://prove2.me/theorems/8ebafe21-24ae-5a46-8655-cc2de4e8090f
-- title:
--   The physical conditional mask channel in completed-core tensor coordinates
-- statement:
--   The physical conditional mask channel in completed-core tensor coordinates.
--
--   The residual labels and the complete core together form the retained subspace. On a residual test label the ambient and residual annihilators coincide.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CoreMaskTwirl.lean

import Definitions.hex_2e.hex_5b.Def_CapacityGap_DualMask
import Definitions.hex_2c.hex_da.Def_CapacityGap_ResidualTwirl
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The physical conditional mask channel in completed-core tensor coordinates. -/
noncomputable section
namespace Nonadditivity.CoreMaskTwirl
open Finset CoreTensor Submodule
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable (B : LinearMap.BilinForm (ZMod p) V) (S : Submodule (ZMod p) V)
    (U : Submodule (ZMod p) (B.orthogonal S))

/-- The residual labels and the complete core together form the retained subspace. -/
def total : Submodule (ZMod p) V := S ⊔ U.map (B.orthogonal S).subtype

/-- On a residual test label the ambient and residual annihilators coincide. -/
def annihilator : B.orthogonal (total B S U) ≃ₗ[ZMod p] (B.restrict (B.orthogonal S)).orthogonal U where
  toFun z :=
    ⟨⟨z.val,fun s hs => z.property s (le_sup_left (b:=U.map (B.orthogonal S).subtype) hs)⟩,
      fun u hu => z.property u.val (le_sup_right (a:=S) (Submodule.mem_map.mpr ⟨u,hu,rfl⟩))⟩
  invFun z :=
    ⟨z.val.val,by
      intro w hw
      obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp ht
      change B (s+u.val) z.val.val=0
      rw [B.add_left,z.val.property _ hs,show B u.val z.val.val=0 from z.property u hu,zero_add]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype V] [DecidableEq V] {d r s : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]







end Nonadditivity.CoreMaskTwirl


