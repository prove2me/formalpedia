-- Prove2me | Theorems.hex_b5.hex_de.Thm_Nonadditivity_PosteriorEntropy_entropy_chain
-- name    : Nonadditivity.PosteriorEntropy.entropy_chain
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:21:45.832998+00:00
-- url     : https://prove2.me/theorems/b5deeb1d-65de-50e0-a11f-8578f1d415cc
-- title:
--   Entropy chain (Posterior Entropy)
-- statement:
--   Splitting a positive-mass cell by a finite statistic decreases its weighted conditional entropy by the mass of the cell times the entropy of the statistic within it.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PosteriorEntropy.lean#L88-L101

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_46.hex_e9.Def_CapacityGap_PosteriorEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Exact chain rule and error bookkeeping at each node of a cq word
ensemble, including answers of probability zero. -/

open Nonadditivity
open Nonadditivity.PosteriorEntropy
open Entropy Channels TreeBudget
open scoped Matrix ComplexOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype d] [DecidableEq d] [Nonempty d]





variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)

omit [DecidableEq X] in
theorem Nonadditivity.PosteriorEntropy.entropy_chain (s : Finset X) (f : X → Y) (h : 0 < mass p s) :
    weightedEntropy p s - ∑ y, weightedEntropy p (cell s f y) = mass p s * shannon (prob p s f) := by sorry
