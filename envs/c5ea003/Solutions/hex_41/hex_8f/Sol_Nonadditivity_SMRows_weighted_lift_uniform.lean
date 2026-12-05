-- Prove2me | solution 1 for Nonadditivity.SMRows.weighted_lift_uniform
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:58.693815+00:00
-- url     : https://prove2.me/submissions/ae34fef6-c177-46b1-be31-ad794fdb6c4f

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_1d.hex_34.Thm_Nonadditivity_SMRows_prefix_mixture

open Nonadditivity
open Nonadditivity.SMRows
open Entropy Finset
open scoped Classical BigOperators
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

theorem solution {d : Type*} [Fintype d] [DecidableEq d]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : X → DensityMatrix d) (cost : X → ℝ) (C : ℝ)
    (uniform : ∀ (S : Finset X) (hS : S.Nonempty),
      (0.424:ℝ) * (Real.log S.card - C) - ∑ x, Bell.uniformOn S x * cost x ≤
        (DensityMatrix.mixture (Bell.uniformOn S) (uniformOn_nonneg S)
          (Bell.uniform_sums_one S hS) ρ).vonNeumann -
          ∑ x, Bell.uniformOn S x * (ρ x).vonNeumann) :
    (0.424:ℝ) * (shannon w - Real.log (1 + Real.log (Fintype.card X)) - C) -
      ∑ x, w x * cost x ≤
        (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  classical
  obtain ⟨S,t,nonemptyS,nonneg,total,mix,overhead⟩ := prefix_mixture w hw hs
  let U j := Bell.uniformOn (S j)
  let σ j := DensityMatrix.mixture (U j) (uniformOn_nonneg _) (Bell.uniform_sums_one _ (nonemptyS j)) ρ
  have avg (f : X → ℝ) : (∑ j, t j * ∑ x, U j x * f x) = ∑ x, w x * f x := by
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_mul, mix x]
  have matrix_eq : (DensityMatrix.mixture w hw hs ρ).matrix = ∑ j, (t j : ℂ) • (σ j).matrix := by
    simp only [σ, DensityMatrix.mixture_matrix, Finset.smul_sum, smul_smul]
    rw [sum_comm (s := univ) (t := univ) (f := fun j x => ((t j : ℂ) * (U j x : ℂ)) • (ρ x).matrix)]
    apply sum_congr rfl
    intro x _
    rw [← sum_smul, mix x, Complex.ofReal_sum]
    simp [U]
  have conc := EntropyMixtures.densityMatrix_entropy_concave _ σ t nonneg total matrix_eq
  have component (j) := mul_le_mul_of_nonneg_left (uniform (S j) (nonemptyS j)) (nonneg j)
  have combined : (∑ j, t j * ((0.424:ℝ) * (Real.log (S j).card - C) -
      ∑ x, U j x * cost x)) ≤ ∑ j, t j * ((σ j).vonNeumann - ∑ x, U j x * (ρ x).vonNeumann) :=
    sum_le_sum fun j _ => component j
  have main_term : (∑ j, t j * ((0.424:ℝ) * (Real.log (S j).card - C))) =
      (0.424:ℝ) * ((∑ j, t j * Real.log (S j).card) - C) := by
    calc
      _ = ∑ j, (0.424:ℝ) * (t j * Real.log (S j).card - t j * C) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← mul_sum, sum_sub_distrib, ← sum_mul, total, one_mul]
  simp only [mul_sub (t _) (_ * _) (∑ _, _), mul_sub (t _) (σ _).vonNeumann (∑ _, _),
    sum_sub_distrib, main_term, avg] at combined
  linarith
