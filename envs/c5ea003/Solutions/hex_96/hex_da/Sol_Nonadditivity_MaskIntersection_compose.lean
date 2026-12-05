-- Prove2me | solution 1 for Nonadditivity.MaskIntersection.compose
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:24:25.108181+00:00
-- url     : https://prove2.me/submissions/c24d9237-a5c4-4077-a452-daa4cfc02712

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_b1.hex_be.Thm_Nonadditivity_MaskAction_conditional_coefficient
import Theorems.hex_be.hex_a8.Thm_Nonadditivity_MaskIntersection_eq_of_coefficients

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

/-! Composition of the physical erasures on a trace-orthogonal Weyl basis. -/

open Nonadditivity
open Nonadditivity.MaskIntersection
open Channels Entropy
open scoped Matrix



variable {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

theorem solution (U : V → unitary (Matrix d d ℂ)) (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (a b : Fin m → Bool) (ρ : DensityMatrix d) :
    (MaskAction.conditionalChannel a U).output ((MaskAction.conditionalChannel b U).output ρ) =
    (MaskAction.conditionalChannel (fun i => a i && b i) U).output ρ := by
  apply DensityMatrix.ext
  apply eq_of_coefficients W hcard horth
  change ∀ v, (((MaskAction.conditionalChannel a U).map ((MaskAction.conditionalChannel b U).map ρ.matrix)) * W v).trace =
    (((MaskAction.conditionalChannel (fun i => a i && b i) U).map ρ.matrix) * W v).trace
  intro v
  simp only [MaskAction.conditional_coefficient U W hconj, Bool.and_eq_true]
  have pair : (∀ i, v i ≠ 0 → a i = true ∧ b i = true) ↔
      ((∀ i, v i ≠ 0 → a i = true) ∧ ∀ i, v i ≠ 0 → b i = true) :=
    ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
     fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
  simp only [pair, ite_and]
