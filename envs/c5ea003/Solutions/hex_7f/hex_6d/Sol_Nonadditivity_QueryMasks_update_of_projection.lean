-- Prove2me | solution 1 for Nonadditivity.QueryMasks.update_of_projection
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:19.08805+00:00
-- url     : https://prove2.me/submissions/487af562-df47-4f53-9af3-b27af302a33b

import Definitions.hex_56.hex_82.Def_CapacityGap_BlockGeometry
import Definitions.hex_ef.hex_cf.Def_CapacityGap_ResidualWords
import Definitions.hex_8e.hex_ba.Def_CapacityGap_CoreMaskTwirl
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Adding a fresh physical coordinate updates the geometric residual
support by its projected cyclic line, for the core and for every enlargement. -/
noncomputable section
namespace Nonadditivity.QueryMasks
open CoreCompletion ChartCore RandomForm SchurProjection
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S : Type*} [Fintype I] [LinearOrder I] [Fintype S] [DecidableEq S]

theorem update (b : I → Bool) (i : I) : DualMask.retained (p:=p) (Function.update b i true) =
    DualMask.retained b ⊔ Submodule.span (ZMod p) {Pi.single i (1:ZMod p)} := by
  have setEq : (Finset.univ.filter fun k => Function.update b i true k=true) =
      insert i (Finset.univ.filter fun k => b k=true) := by
    ext k
    by_cases h : k=i <;> simp [h]
  unfold DualMask.retained maskSpan
  rw [setEq]
  simp only [Finset.coe_insert,Set.image_insert_eq,Submodule.span_insert,Pi.basisFun_apply]
  rw [sup_comm]





end Nonadditivity.QueryMasks

end

/-! Adding a fresh physical coordinate updates the geometric residual
support by its projected cyclic line, for the core and for every enlargement. -/

open Nonadditivity
open Nonadditivity.QueryMasks
open CoreCompletion ChartCore RandomForm SchurProjection
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S : Type*} [Fintype I] [LinearOrder I] [Fintype S] [DecidableEq S]

theorem solution (B : LinearMap.BilinForm (ZMod p) (I → ZMod p))
    (S : Submodule (ZMod p) (I → ZMod p)) (b : I → Bool)
    (U : Submodule (ZMod p) (B.orthogonal S)) (hb : DualMask.retained b = CoreMaskTwirl.total B S U)
    (i : I) (v : B.orthogonal S) (h : Pi.single i (1:ZMod p)-v.val ∈ S) :
    DualMask.retained (Function.update b i true) = CoreMaskTwirl.total B S (U ⊔ Submodule.span (ZMod p) {v}) := by
  rw [update,hb]
  simp only [CoreMaskTwirl.total,Submodule.map_sup,Submodule.map_subtype_span_singleton,←sup_assoc]
  let L := S ⊔ U.map (B.orthogonal S).subtype
  let e : I → ZMod p := Pi.single i 1
  have hc : e-v.val ∈ L := le_sup_left (a:=S) (b:=U.map (B.orthogonal S).subtype) h
  change L ⊔ Submodule.span (ZMod p) {e}=L ⊔ Submodule.span (ZMod p) {v.val}
  apply le_antisymm
  · apply sup_le le_sup_left
    rw [Submodule.span_singleton_le_iff_mem]
    have h₁ := le_sup_left (a:=L) (b:=Submodule.span (ZMod p) {v.val}) hc
    have h₂ := le_sup_right (a:=L) (b:=Submodule.span (ZMod p) {v.val}) (Submodule.mem_span_singleton_self _)
    simpa only [sub_add_cancel] using (L⊔Submodule.span (ZMod p) {v.val}).add_mem h₁ h₂
  · apply sup_le le_sup_left
    rw [Submodule.span_singleton_le_iff_mem]
    have h₁ := le_sup_left (a:=L) (b:=Submodule.span (ZMod p) {e}) hc
    have h₂ := le_sup_right (a:=L) (b:=Submodule.span (ZMod p) {e}) (Submodule.mem_span_singleton_self _)
    simpa only [sub_sub_cancel] using (L⊔Submodule.span (ZMod p) {e}).sub_mem h₂ h₁
