-- Prove2me | Theorems.hex_84.hex_21.Thm_Nonadditivity_SMRows_weighted_block_of_word
-- name    : Nonadditivity.SMRows.weighted_block_of_word
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:31.604792+00:00
-- url     : https://prove2.me/theorems/84215f88-2c96-5f55-b884-4e16c697c50b
-- title:
--   Expected word information after applying the one-block row lemma on each
-- statement:
--   Expected word information after applying the one-block row lemma on each
--   positive-mass prefix. Exceptional blocks cost their entire classical entropy.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMWeightedBlock.lean#L69-L191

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

namespace Nonadditivity.SMRows
open Entropy Finset TreeBudget PosteriorEntropy
open scoped Classical MatrixOrder ComplexOrder

variable {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]



end Nonadditivity.SMRows

open Nonadditivity
open Entropy Finset TreeBudget PosteriorEntropy
open scoped Classical MatrixOrder ComplexOrder

theorem Nonadditivity.SMRows.weighted_block_of_word {p m n B : ℕ} [Fact p.Prime] {t : ℝ}
    {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]
    (answerCost : ℝ) (hcost : 0≤answerCost) (hB : 0 < B) (b q : Fin n → ℕ) (reg : Finset (Fin n)) (hq : ∀ j ∈ reg, 0 < q j)
    (hb : ∀ j,b j ≤ m) (ratio : ∀ j ∈ reg,(b j : ℝ) ≤ 1.07*t*q j) (ht : 0 ≤ t)
    (w : X → ℝ) (hw : ∀ x,0≤w x) (hs : ∑ x,w x=1) (ρ : X → DensityMatrix d)
    (f : ∀ j, X → Fin (b j) → ZMod p) (inj : ∀ x y,(∀ j,f j x=f j y) → x=y)
    (g : ∀ j, Fin (q j) → (Fin (b j) → ZMod p) → ZMod p)
    (E : ∀ j, Fin (q j) → ZMod p → Matrix d d ℂ)
    (h₁ : ∀ j i y, E j i y ≤ 1)
    (singleBlock : ∀ j ∈ reg, ∀ (v : (Fin (b j) → ZMod p) → ℝ)
      (hv : ∀ x,0≤v x) (sumv : ∑ x,v x=1) (σ : (Fin (b j) → ZMod p) → DensityMatrix d),
      0.424*(shannon v - Real.log (1+(b j:ℝ)*Real.log p) - Real.log (B:ℝ) - Real.log p)
        - ((b j:ℝ)*answerCost/q j)*(∑ i, ∑ x,v x*(1-( (σ x).matrix * E j i (g j i x)).trace.re)) ≤
      (DensityMatrix.mixture v hv sumv σ).vonNeumann - ∑ x,v x*(σ x).vonNeumann) :
    0.424 * shannon w -
        ((n:ℝ)*(0.424*(Real.log (1+(m:ℝ)*Real.log p)+Real.log (B:ℝ)+Real.log p))
          + (regᶜ.card:ℝ)*(0.424*m*Real.log p)) -
        1.07*t*answerCost*(∑ j, ∑ i, ∑ x,w x*(1-((ρ x).matrix*E j i (g j i (f j x))).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x,w x*(ρ x).vonNeumann := by sorry
