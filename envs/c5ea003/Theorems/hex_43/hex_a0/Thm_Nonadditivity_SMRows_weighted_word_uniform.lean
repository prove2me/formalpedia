-- Prove2me | Theorems.hex_43.hex_a0.Thm_Nonadditivity_SMRows_weighted_word_uniform
-- name    : Nonadditivity.SMRows.weighted_word_uniform
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:42.320891+00:00
-- url     : https://prove2.me/theorems/43a0c18e-afc7-5735-987c-91e72a5e4822
-- title:
--   The harmonic loss and the row-error sum written with the alphabet and
-- statement:
--   The harmonic loss and the row-error sum written with the alphabet and
--   normalization of the row-query lemma. Here `reject i x` is the rejection
--   probability of the true answer in word state `ρ x`.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMWeightedMixture.lean#L55-L86

import Definitions.hex_be.hex_c4.Def_CapacityGap_SMMixtureRows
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

open Nonadditivity
open Nonadditivity.SMRows
open Entropy Finset
open scoped Classical BigOperators
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

theorem Nonadditivity.SMRows.weighted_word_uniform {p b q B : ℕ} [NeZero p]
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
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by sorry
