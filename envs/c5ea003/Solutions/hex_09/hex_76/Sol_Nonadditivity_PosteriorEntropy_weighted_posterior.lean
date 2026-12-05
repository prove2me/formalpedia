-- Prove2me | solution 1 for Nonadditivity.PosteriorEntropy.weighted_posterior
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:21:58.248204+00:00
-- url     : https://prove2.me/submissions/a1515aab-c5d0-4e75-af11-5d62b3815a18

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
theorem solution (s : Finset X) :
    (mass p s : ℂ) • (posterior p hp ρ s).matrix = ∑ x ∈ s, (p x:ℂ) • (ρ x).matrix := by
  by_cases h : 0 < mass p s
  · simp only [posterior, dif_pos h, DensityMatrix.mixture_matrix,Finset.smul_sum,smul_smul]
    rw [← Finset.sum_coe_sort s (fun x => (p x:ℂ) • (ρ x).matrix)]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    rw [Complex.ofReal_div]
    field_simp [show (mass p s : ℂ) ≠ 0 by exact_mod_cast h.ne']
  · have hz : mass p s = 0 := le_antisymm (le_of_not_gt h) (Finset.sum_nonneg fun x _ => hp x)
    rw [hz,Complex.ofReal_zero,zero_smul]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have ub := Finset.single_le_sum (f := p) (fun y _ => hp y) hx
    change p x ≤ mass p s at ub
    rw [hz] at ub
    simp [le_antisymm ub (hp x)]
