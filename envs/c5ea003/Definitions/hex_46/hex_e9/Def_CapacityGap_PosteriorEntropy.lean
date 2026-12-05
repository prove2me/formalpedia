-- Prove2me | Definitions.hex_46.hex_e9.Def_CapacityGap_PosteriorEntropy
-- name    : CapacityGap_PosteriorEntropy
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:08:57.689326+00:00
-- url     : https://prove2.me/theorems/46e977c4-e6a8-5c76-85ed-3626ae0cee22
-- title:
--   Exact chain rule and error bookkeeping at each node of a cq word
-- statement:
--   Exact chain rule and error bookkeeping at each node of a cq word
--   ensemble, including answers of probability zero.
--
--   Unnormalized classical entropy, valid also at an empty cell. P(cell) times its Holevo information minus a third of its classical entropy.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PosteriorEntropy.lean

import Definitions.hex_49.hex_80.Def_CapacityGap_BinaryDPI
import Definitions.hex_4a.hex_56.Def_CapacityGap_Collision
import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_72.hex_b5.Def_CapacityGap_TreeBudget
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

def cell (s : Finset X) (f : X → Y) (y : Y) := s.filter (fun x => f x = y)

omit [DecidableEq X] in
theorem cell_sum {G : Type*} [AddCommMonoid G] (s : Finset X) (f : X → Y) (g : X → G) :
    (∑ y, ∑ x ∈ cell s f y, g x) = ∑ x ∈ s, g x := by
  simp only [cell,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)

def posterior (s : Finset X) : DensityMatrix d :=
  if h : 0 < mass p s then
    DensityMatrix.mixture (fun x : s => p x / mass p s) (fun x => div_nonneg (hp x) h.le)
      (by rw [← Finset.sum_div,Finset.sum_coe_sort]; exact div_self h.ne') (fun x : s => ρ x)
  else maximallyMixed d



def prob (s : Finset X) (f : X → Y) (y : Y) := mass p (cell s f y) / mass p s

omit [DecidableEq X] in
theorem prob_sum (s : Finset X) (f : X → Y) (h : 0 < mass p s) : ∑ y, prob p s f y = 1 := by
  simp only [prob,← Finset.sum_div,mass,cell_sum]
  exact div_self h.ne'

omit [DecidableEq X] [Fintype Y] in
theorem prob_pos (hp : ∀ x, 0 ≤ p x) (s : Finset X) (f : X → Y) (y : Y) : 0 ≤ prob p s f y :=
  div_nonneg (Finset.sum_nonneg fun x _ => hp x) (Finset.sum_nonneg fun x _ => hp x)



/-- Unnormalized classical entropy, valid also at an empty cell. -/
def weightedEntropy (s : Finset X) := mass p s * Real.log (mass p s) - ∑ x ∈ s, p x * Real.log (p x)

/-- P(cell) times its Holevo information minus a third of its classical entropy. -/
def score (s : Finset X) := mass p s * (posterior p hp ρ s).vonNeumann -
  ∑ x ∈ s, p x*(ρ x).vonNeumann - weightedEntropy p s / 3









end Nonadditivity.PosteriorEntropy


