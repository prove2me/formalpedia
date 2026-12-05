-- Prove2me | solution 1 for Nonadditivity.ListRecovery.corrected_fraction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:18:19.439537+00:00
-- url     : https://prove2.me/submissions/b9f0ad72-057a-4590-ac2d-cbbb433ab5e4

import Definitions.hex_17.hex_52.Def_CapacityGap_ListRecovery
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! List recovery for the uniform linear rectangle appearing after Schur
complementation of an alternating form. All counts are finite. -/
noncomputable section
namespace Nonadditivity.ListRecovery

open Finset

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [Fintype V]





















section Alternating

open RandomForm
variable {I Q B : Type*} [LinearOrder I] [Fintype I] [Fintype Q] [DecidableEq Q]
  [Fintype B] [DecidableEq B]





private def signedShift (forward : Prop) [Decidable forward] (c : K) : K ≃ K where
  toFun x := (if forward then x else -x) + c
  invFun y := if forward then y - c else -(y-c)
  left_inv x := by by_cases h : forward <;> simp [h]
  right_inv x := by by_cases h : forward <;> simp [h]





end Alternating














end Nonadditivity.ListRecovery

end

/-! List recovery for the uniform linear rectangle appearing after Schur
complementation of an alternating form. All counts are finite. -/

open Nonadditivity
open Nonadditivity.ListRecovery

open Finset

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [Fintype V]























open RandomForm
variable {I Q B : Type*} [LinearOrder I] [Fintype I] [Fintype Q] [DecidableEq Q]
  [Fintype B] [DecidableEq B]

omit [DecidableEq Q] in

theorem solution (row : Q ↪ I) (col : B ↪ I) (h : ∀ i j, row i ≠ col j)
    (C : ({e // e ∉ Set.range (rectangleEdges row col h)} → K) → Matrix Q B K)
    [Fintype ((B → K) →ₗ[K] (Q → K))] (E : Finset ((B → K) →ₗ[K] (Q → K)))
    [DecidableEq ((B → K) →ₗ[K] (Q → K))] :
    ((univ.filter (fun J => (correctedRectangle row col h C J).toLin' ∈ E)).card:ℝ) /
      Fintype.card (UpperPairs I → K) = (E.card:ℝ) / Fintype.card ((B → K) →ₗ[K] (Q → K)) := by
  classical
  let edges := rectangleEdges row col h
  let Extra := {e : UpperPairs I // e ∉ Set.range edges} → K
  let M := (B → K) →ₗ[K] (Q → K)
  let twist (o : Extra) : (Q × B → K) ≃ M :=
    (Equiv.piCongrRight (fun z : Q × B => signedShift (row z.1 < col z.2) (C o z.1 z.2))).trans
    ((Equiv.curry Q B K).trans Matrix.toLin'.toEquiv)
  let F : (UpperPairs I → K) ≃ M × Extra :=
    (coordinateSplit edges).trans ((Equiv.prodComm _ _).trans
      ((Equiv.prodCongrRight twist).trans (Equiv.prodComm _ _)))
  have heq (J : UpperPairs I → K) : (F J).1 = (correctedRectangle row col h C J).toLin' := rfl
  have hcard : (univ.filter (fun J => (correctedRectangle row col h C J).toLin' ∈ E)).card =
      (E ×ˢ (univ : Finset Extra)).card := by
    apply Finset.card_equiv F
    intro J
    simp [heq]
  have hdim : Fintype.card (UpperPairs I → K) = Fintype.card M * Fintype.card Extra := by
    simpa using Fintype.card_congr F
  rw [hcard, hdim, Finset.card_product, Finset.card_univ]
  push_cast
  have hExtra : (Fintype.card Extra : ℝ) ≠ 0 := by
    letI : Nonempty Extra := ⟨fun _ => 0⟩
    exact_mod_cast Fintype.card_ne_zero (α := Extra)
  change _ / ((Fintype.card M : ℝ) * (Fintype.card Extra : ℝ)) = _ / (Fintype.card M : ℝ)
  rw [mul_div_mul_right _ _ hExtra]
