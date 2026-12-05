-- Prove2me | Theorems.hex_9b.hex_7e.Thm_Nonadditivity_BlockRecovery_sum_questions
-- name    : Nonadditivity.BlockRecovery.sum_questions
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:10:15.970551+00:00
-- url     : https://prove2.me/theorems/9b7e4bb4-e7d3-5a62-93ae-bee67d89dabe
-- title:
--   Condition successively on heterogeneous coordinates
-- statement:
--   Condition successively on heterogeneous coordinates. Node charges are
--   weighted on the original full words, so summing over prefixes preserves
--   the same global error law even for correlated words.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BlockRecovery.lean#L12-L41

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_46.hex_e9.Def_CapacityGap_PosteriorEntropy
import Definitions.hex_d1.hex_46.Def_Nonadditivity_EntropyMixtures
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.TreeNodes
end Nonadditivity.TreeNodes

/-! Summing actual cq conditional information for separate channel uses.
The word coordinates can have different finite alphabets in different
uses, and their joint law is arbitrary. -/

open Nonadditivity
open Finset Entropy TreeBudget PosteriorEntropy
open scoped Matrix MatrixOrder ComplexOrder
variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in

theorem Nonadditivity.BlockRecovery.sum_questions (D : Finset X → ℝ) (leaf : ∀ s : Finset X, s.card≤1 → 0≤D s)
    (n : ℕ) (Y : Fin n → Type*) [∀ j,Fintype (Y j)] [∀ j,DecidableEq (Y j)]
    (f : ∀ i, X → Y i) (cost : Fin n → X → ℝ)
    (node : ∀ i s, (∑ y, D (cell s (f i) y)) - (∑ x ∈ s, cost i x) ≤ D s)
    (s : Finset X) (separates : ∀ x ∈ s, ∀ y ∈ s, (∀ i, f i x=f i y) → x=y) :
    -(∑ x ∈ s, ∑ i, cost i x) ≤ D s := by sorry
