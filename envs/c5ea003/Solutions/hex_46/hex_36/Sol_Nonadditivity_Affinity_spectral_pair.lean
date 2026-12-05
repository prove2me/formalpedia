-- Prove2me | solution 1 for Nonadditivity.Affinity.spectral_pair
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T01:23:40.727961+00:00
-- url     : https://prove2.me/submissions/c161482a-cc03-4523-9346-e2c624e717b1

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

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/

open Nonadditivity
open Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (U V : unitary (Mat d)) (f g : d → ℝ) :
    (spectral U f * spectral V g).trace.re = ∑ i, ∑ j, f i * g j * mix U V i j := by
  let F : Mat d := Matrix.diagonal fun i => (f i : ℂ)
  let G : Mat d := Matrix.diagonal fun i => (g i : ℂ)
  let B := star U * V
  have hcyc : (spectral U f * spectral V g).trace = (F * (B : Mat d) * G * (star B : unitary (Mat d))).trace := by
    unfold spectral
    simp only [Unitary.conjStarAlgAut_apply, B, F, G, Submonoid.coe_mul, star_mul, star_star,
      Unitary.coe_star, Matrix.mul_assoc]
    rw [← Matrix.trace_mul_cycle']
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := F * (B : Mat d) * G), F, G, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Unitary.coe_star, Matrix.star_apply, Complex.re_sum, mix]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (((f i : ℂ) * (B : Mat d) i j * (g j : ℂ)) * star ((B : Mat d) i j)).re = _
  rw [show (((f i : ℂ) * (B : Mat d) i j * (g j : ℂ)) * star ((B : Mat d) i j)) =
    (f i : ℂ) * (g j : ℂ) * ((B : Mat d) i j * conj ((B : Mat d) i j)) by rw [Complex.star_def]; ring]
  simp [Complex.mul_conj, ← Complex.ofReal_mul, B]
