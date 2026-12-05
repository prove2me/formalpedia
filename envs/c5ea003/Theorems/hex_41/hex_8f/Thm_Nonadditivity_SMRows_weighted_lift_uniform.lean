-- Prove2me | Theorems.hex_41.hex_8f.Thm_Nonadditivity_SMRows_weighted_lift_uniform
-- name    : Nonadditivity.SMRows.weighted_lift_uniform
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:30.897364+00:00
-- url     : https://prove2.me/theorems/418ffd54-ee22-5a13-aa5e-3de4468991dc
-- title:
--   SM, row-query lemma, Step 3
-- statement:
--   SM, row-query lemma, Step 3. Any bound for uniform subsets, with a cost
--   linear in the word law, extends to arbitrary words with harmonic overhead.
--   The information on the right is the ordinary Holevo information in nats.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMWeightedMixture.lean#L7-L53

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

theorem Nonadditivity.SMRows.weighted_lift_uniform {d : Type*} [Fintype d] [DecidableEq d]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : X → DensityMatrix d) (cost : X → ℝ) (C : ℝ)
    (uniform : ∀ (S : Finset X) (hS : S.Nonempty),
      (0.424:ℝ) * (Real.log S.card - C) - ∑ x, Bell.uniformOn S x * cost x ≤
        (DensityMatrix.mixture (Bell.uniformOn S) (uniformOn_nonneg S)
          (Bell.uniform_sums_one S hS) ρ).vonNeumann -
          ∑ x, Bell.uniformOn S x * (ρ x).vonNeumann) :
    (0.424:ℝ) * (shannon w - Real.log (1 + Real.log (Fintype.card X)) - C) -
      ∑ x, w x * cost x ≤
        (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by sorry
