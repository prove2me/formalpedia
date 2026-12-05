-- Prove2me | solution 1 for Nonadditivity.PosteriorEntropy.entropy_chain
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:21:51.21757+00:00
-- url     : https://prove2.me/submissions/d9aa6074-bbd0-4cfa-aa13-c3ead006a9cb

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
noncomputable section
namespace Nonadditivity.PosteriorEntropy
open Entropy Channels TreeBudget
open scoped Matrix ComplexOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype d] [DecidableEq d] [Nonempty d]





variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)

















omit [DecidableEq X] [Fintype Y] in
theorem weighted_probability (s : Finset X) (f : X → Y) (h : 0 < mass p s) (y : Y) :
    mass p s * prob p s f y = mass p (cell s f y) := by
  unfold prob
  field_simp [h.ne']







end Nonadditivity.PosteriorEntropy

end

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
theorem solution (s : Finset X) (f : X → Y) (h : 0 < mass p s) :
    weightedEntropy p s - ∑ y, weightedEntropy p (cell s f y) = mass p s * shannon (prob p s f) := by
  have e (y : Y) : mass p s * (prob p s f y * Real.log (prob p s f y)) =
      mass p (cell s f y) * Real.log (mass p (cell s f y)) -
      mass p (cell s f y)*Real.log (mass p s) := by
    rw [← mul_assoc, weighted_probability p s f h,prob]
    by_cases z : mass p (cell s f y) = 0
    · simp [z]
    · rw [Real.log_div z h.ne']; ring
  have total : (∑ y, mass p (cell s f y)) = mass p s := cell_sum s f p
  simp only [weightedEntropy,shannon,mul_neg,Finset.mul_sum,e,Finset.sum_sub_distrib,cell_sum,
    ← Finset.sum_mul,total]
  ring
