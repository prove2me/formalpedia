-- Prove2me | solution 1 for Nonadditivity.Affinity.disagreement_eq
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:05:17.535081+00:00
-- url     : https://prove2.me/submissions/964749d8-d2d2-4433-af9d-c7431fa3acc1

import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
import Definitions.hex_30.hex_84.Def_CapacityGap_WindowTests
import Definitions.hex_d5.hex_51.Def_Nonadditivity_ChannelExtensions
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]




















theorem mix_row (U V : unitary (Mat d)) (i : d) : ∑ j, mix U V i j = 1 := by
  let B := star U * V
  have h := congrArg (fun A : Mat d => A i i) (Unitary.coe_mul_star_self B)
  simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj, Matrix.one_apply_eq] at h
  unfold mix
  change (∑ j, Complex.normSq ((B : Mat d) i j)) = 1
  exact_mod_cast h












































end Nonadditivity.Affinity

end

/-! Spectral window tests from the pair law of finite, possibly singular density matrices. -/

open Nonadditivity
open Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {L : Type*} [Fintype L] [DecidableEq L]

theorem solution (a b : DensityMatrix d) (τ υ : ℝ → Option L)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0) :
    1-agreedMass a b τ υ =
      ∑ i, ∑ j, if τ (a.weights i) = υ (b.weights j) then 0
        else a.weights i * mix (basis a) (basis b) i j := by
  let w (i j : d) := a.weights i * mix (basis a) (basis b) i j
  have hnorm : (∑ i, ∑ j, w i j) = 1 := by
    simp only [w, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]
  have rearr : agreedMass a b τ υ = ∑ i, ∑ j, ∑ l,
      (a.weights i * Nonadditivity.Affinity.bit τ l (a.weights i)) * Nonadditivity.Affinity.bit υ l (b.weights j) *
        mix (basis a) (basis b) i j := by
    rw [agreedMass, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [← hnorm, rearr, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases tx : τ (a.weights i) with
  | none =>
    have hzero := hc i tx
    simp [w, Nonadditivity.Affinity.bit, hzero]
  | some l =>
    cases ty : υ (b.weights j) with
    | none => simp [w, Nonadditivity.Affinity.bit, tx, ty]
    | some v =>
      by_cases h : l=v <;> simp [w, Nonadditivity.Affinity.bit, tx, ty, h, mul_ite, ite_mul]
