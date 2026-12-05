-- Prove2me | Theorems.hex_62.hex_5d.Thm_Nonadditivity_SMRows_weighted_prefix_information
-- name    : Nonadditivity.SMRows.weighted_prefix_information
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:38.747812+00:00
-- url     : https://prove2.me/theorems/625de369-7f5d-5a65-bcc2-bb70a9e6a07f
-- title:
--   The cq chain rule, with a cost attached to each word of each block
-- statement:
--   The cq chain rule, with a cost attached to each word of each block.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMWeightedBlock.lean#L12-L61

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

namespace Nonadditivity.BlockRecovery
end Nonadditivity.BlockRecovery

namespace Nonadditivity.TreeNodes
end Nonadditivity.TreeNodes

/-! Conditioning on prefixes of blocks for the independent-row argument.
All conditional states are barycentres of the same ensemble. -/

open Nonadditivity
open Entropy Finset TreeBudget PosteriorEntropy
open scoped Classical MatrixOrder ComplexOrder

variable {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]

omit [DecidableEq X] in

theorem Nonadditivity.SMRows.weighted_prefix_information {n : ℕ} (V : Fin n → Type*) [∀ j,Fintype (V j)]
    [∀ j,DecidableEq (V j)] (f : ∀ j, X → V j)
    (inj : ∀ x y,(∀ j,f j x=f j y) → x=y)
    (w : X → ℝ) (hw : ∀ x,0≤w x) (hs : ∑ x,w x=1) (ρ : X → DensityMatrix d)
    (cost : Fin n → X → ℝ)
    (localBound : ∀ j s, 0 < mass w s →
      mass w s * (0.424 * shannon (prob w s (f j)) -
        ((posterior w hw ρ s).vonNeumann -
          ∑ y, prob w s (f j) y * (posterior w hw ρ (cell s (f j) y)).vonNeumann))
        ≤ ∑ x ∈ s,w x * cost j x) :
    0.424 * shannon w - (∑ x,w x * ∑ j,cost j x) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x,w x*(ρ x).vonNeumann := by sorry
