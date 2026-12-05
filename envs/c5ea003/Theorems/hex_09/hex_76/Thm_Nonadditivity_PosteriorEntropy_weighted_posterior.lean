-- Prove2me | Theorems.hex_09.hex_76.Thm_Nonadditivity_PosteriorEntropy_weighted_posterior
-- name    : Nonadditivity.PosteriorEntropy.weighted_posterior
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:21:52.045386+00:00
-- url     : https://prove2.me/theorems/09767620-eb1a-59d7-bd98-25f2ec167eae
-- title:
--   Weighted posterior (Posterior Entropy)
-- statement:
--   Multiplying a posterior density matrix by the mass of its conditioning event recovers the unnormalized weighted sum of the states in that event.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PosteriorEntropy.lean#L31-L50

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
theorem Nonadditivity.PosteriorEntropy.weighted_posterior (s : Finset X) :
    (mass p s : ℂ) • (posterior p hp ρ s).matrix = ∑ x ∈ s, (p x:ℂ) • (ρ x).matrix := by sorry
