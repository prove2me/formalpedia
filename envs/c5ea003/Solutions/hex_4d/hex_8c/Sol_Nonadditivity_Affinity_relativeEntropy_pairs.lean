-- Prove2me | solution 1 for Nonadditivity.Affinity.relativeEntropy_pairs
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T01:25:40.86051+00:00
-- url     : https://prove2.me/submissions/ba7eb0e8-22dd-4866-9927-cf0875f770c5

import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
import Definitions.hex_d5.hex_51.Def_Nonadditivity_ChannelExtensions
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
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
import Theorems.hex_46.hex_36.Thm_Nonadditivity_Affinity_spectral_pair

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]










theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm









theorem mix_row (U V : unitary (Mat d)) (i : d) : ∑ j, mix U V i j = 1 := by
  let B := star U * V
  have h := congrArg (fun A : Mat d => A i i) (Unitary.coe_mul_star_self B)
  simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj, Matrix.one_apply_eq] at h
  unfold mix
  change (∑ j, Complex.normSq ((B : Mat d) i j)) = 1
  exact_mod_cast h



theorem same_log (a : DensityMatrix d) :
    (a.matrix * logState a).trace.re = ∑ i, a.weights i * Real.log (a.weights i) := by
  conv_lhs => rw [← spectral_weights a]
  unfold logState spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    show star (basis a : Mat d) * (basis a : Mat d) = 1 from Unitary.coe_star_mul_self _,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp [← Complex.ofReal_mul]








































end Nonadditivity.Affinity

end

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/

open Nonadditivity
open Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (a b : DensityMatrix d) :
    relativeEntropy a b = ∑ i, ∑ j, (a.weights i * mix (basis a) (basis b) i j) *
      (Real.log (a.weights i) - Real.log (b.weights j)) := by
  rw [relativeEntropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, same_log]
  have hcross := spectral_pair (basis a) (basis b) a.weights (Real.log ∘ b.weights)
  rw [spectral_weights] at hcross
  change (_ - (a.matrix * spectral (basis b) (Real.log ∘ b.weights)).trace.re) = _
  rw [hcross, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => lhs; rw [← mul_one (a.weights i * _), ← mix_row (basis a) (basis b) i, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Function.comp_apply]
  ring
