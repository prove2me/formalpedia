-- Prove2me | solution 1 for Nonadditivity.SMRows.weighted_word_uniform
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:29.440907+00:00
-- url     : https://prove2.me/submissions/1b147217-7077-4ece-8490-a6aac5264407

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
import Theorems.hex_41.hex_8f.Thm_Nonadditivity_SMRows_weighted_lift_uniform

open Nonadditivity
open Nonadditivity.SMRows
open Entropy Finset
open scoped Classical BigOperators
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

theorem solution {p b q B : ℕ} [NeZero p]
    {d : Type*} [Fintype d] [DecidableEq d]
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d) (answerCost : ℝ) (reject : Fin q → (Fin b → ZMod p) → ℝ)
    (uniform : ∀ (S : Finset (Fin b → ZMod p)) (hS : S.Nonempty),
      (0.424:ℝ) * (Real.log S.card - Real.log (B:ℝ) - Real.log p) -
        ((b:ℝ)*answerCost/q) * (∑ x, Bell.uniformOn S x * ∑ i, reject i x) ≤
      (DensityMatrix.mixture (Bell.uniformOn S) (uniformOn_nonneg S)
        (Bell.uniform_sums_one S hS) ρ).vonNeumann -
        ∑ x, Bell.uniformOn S x * (ρ x).vonNeumann) :
    (0.424:ℝ) * (shannon w - Real.log (1 + b * Real.log p) -
      Real.log (B:ℝ) - Real.log p) -
        ((b:ℝ)*answerCost/q) * (∑ i, ∑ x, w x * reject i x) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  classical
  let k := (b:ℝ)*answerCost/q
  have gather (u : (Fin b → ZMod p) → ℝ) :
      (∑ x, u x * (k * ∑ i, reject i x)) = k * (∑ x, u x * ∑ i, reject i x) := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  have lifted := weighted_lift_uniform w hw hs ρ (fun x => k * ∑ i, reject i x)
    (Real.log (B:ℝ) + Real.log p) (fun S hS => by
      rw [gather, ← sub_sub]
      exact uniform S hS)
  have alphabet : Real.log (Fintype.card (Fin b → ZMod p)) = b * Real.log p := by
    simp [ZMod.card, Real.log_pow]
  rw [gather, alphabet, ← sub_sub] at lifted
  rw [sum_comm (s := univ) (t := univ) (f := fun i x => w x * reject i x)]
  simpa only [k, Finset.mul_sum] using lifted
