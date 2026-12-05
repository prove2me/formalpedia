-- Prove2me | solution 1 for Nonadditivity.CoreTensor.residual_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:12:22.292049+00:00
-- url     : https://prove2.me/submissions/195e4c57-11bb-4f24-9733-b99bf5b9f5da

import Definitions.hex_a4.hex_8d.Def_CapacityGap_CoreTensor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! Tensor factors on a completed core, for the same physical Weyl representation. -/

open Nonadditivity
open Nonadditivity.CoreTensor
open Finset Submodule
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V]

omit [DecidableEq V] in

theorem solution [FiniteDimensional (ZMod p) V] (B : LinearMap.BilinForm (ZMod p) V)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (S : Submodule (ZMod p) V)
    (hcore : CoreCompletion.radical B S=⊥) :
    IsCompl S (B.orthogonal S) ∧ (B.restrict S).Nondegenerate ∧ (B.restrict (B.orthogonal S)).Nondegenerate := by
  have coreAlt : (B.restrict S).IsAlt := fun x => ha x.val
  have ns : (B.restrict S).Nondegenerate := coreAlt.isRefl.nondegenerate_iff_separatingLeft.mpr (by
    intro x hx
    apply Subtype.ext
    have hmem : x.val ∈ CoreCompletion.radical B S := ⟨x.property,fun y hy => hx ⟨y,hy⟩⟩
    rwa [hcore] at hmem)
  have hcomp := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl ns
  refine ⟨hcomp,ns,?_⟩
  have hAlt : (B.restrict (B.orthogonal S)).IsAlt := fun x => ha x.val
  apply hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  apply Subtype.ext
  apply hn.1
  intro y
  obtain ⟨s,hs,t,ht,rfl⟩ : ∃ s ∈ S, ∃ t ∈ B.orthogonal S, s+t=y := by
    rw [←Submodule.mem_sup,hcomp.sup_eq_top]
    exact Submodule.mem_top
  have hxs := ha.isRefl s x.val (x.property s hs)
  have hxt : B x.val t=0 := hx ⟨t,ht⟩
  simp [hxs,hxt]
