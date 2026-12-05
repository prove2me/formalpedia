-- Prove2me | solution 1 for Nonadditivity.Collision.erase_sum
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:11:31.030589+00:00
-- url     : https://prove2.me/submissions/82970014-763f-4765-93a7-d7f2a687d44f

import Definitions.hex_4a.hex_56.Def_CapacityGap_Collision
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The common classical law for conditional collision scores

For positive `X`, the pointwise weights are Hilbert–Schmidt overlaps with
unitary translates of `X`. The same weights work for every coordinate
subgroup, including subgroups related by successive mask enlargements. -/


open Nonadditivity
open Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]











variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

theorem solution (A : Finset (Fin m)) (f : V → ℝ) :
    (∑ y, f (MaskAction.erase (fun i => decide (i ∈ A)) y)) =
      (p:ℝ)^A.card * ∑ y, if ∀ i ∈ A, y i = 0 then f y else 0 := by
  classical
  let E := Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ => ZMod p)
  let B := {i : Fin m // i ∉ A}
  let r := fun (a : A → ZMod p) (b : B → ZMod p) => E.symm (a,b)
  have er (a : A → ZMod p) (b : B → ZMod p) :
      MaskAction.erase (fun i => decide (i ∈ A)) (r a b) = r 0 b := by
    ext i
    by_cases hi : i ∈ A <;> simp [MaskAction.erase, E, r, Equiv.piEquivPiSubtypeProd, hi]
  have zero (a : A → ZMod p) (b : B → ZMod p) :
      (∀ i ∈ A, r a b i = 0) ↔ a = 0 := by
    constructor
    · intro h
      ext ⟨i,hi⟩
      simpa [r,E,Equiv.piEquivPiSubtypeProd,hi] using h i hi
    · rintro rfl i hi
      simp [r,E,Equiv.piEquivPiSubtypeProd,hi]
  rw [← E.symm.sum_comp (fun y => f (MaskAction.erase (fun i => decide (i ∈ A)) y)),
      ← E.symm.sum_comp (fun y => if ∀ i ∈ A, y i = 0 then f y else 0),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
  change (∑ a : A → ZMod p, ∑ b : B → ZMod p,
      f (MaskAction.erase (fun i => decide (i ∈ A)) (r a b))) =
    (p:ℝ)^A.card * ∑ a : A → ZMod p, ∑ b : B → ZMod p,
      if ∀ i ∈ A, r a b i = 0 then f (r a b) else 0
  simp_rw [er, zero, Finset.sum_ite_irrel]
  simp
