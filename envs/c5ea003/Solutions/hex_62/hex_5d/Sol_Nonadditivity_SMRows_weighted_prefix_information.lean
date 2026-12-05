-- Prove2me | solution 1 for Nonadditivity.SMRows.weighted_prefix_information
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:45.209894+00:00
-- url     : https://prove2.me/submissions/e40917ec-b5ce-4162-8586-5ebf5336ef63

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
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
import Theorems.hex_9b.hex_7e.Thm_Nonadditivity_BlockRecovery_sum_questions
import Theorems.hex_b5.hex_de.Thm_Nonadditivity_PosteriorEntropy_entropy_chain
import Theorems.hex_09.hex_76.Thm_Nonadditivity_PosteriorEntropy_weighted_posterior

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



omit [DecidableEq X] in
theorem score_chain (s : Finset X) (f : X → Y) (h : 0 < mass p s) :
    score p hp ρ s - ∑ y, score p hp ρ (cell s f y) =
      mass p s * ((posterior p hp ρ s).vonNeumann -
        (∑ y, prob p s f y * (posterior p hp ρ (cell s f y)).vonNeumann) - shannon (prob p s f)/3) := by
  have chain := entropy_chain p s f h
  have mulsum : mass p s * (∑ y, prob p s f y*(posterior p hp ρ (cell s f y)).vonNeumann) =
      ∑ y, mass p (cell s f y) * (posterior p hp ρ (cell s f y)).vonNeumann := by
    simp only [Finset.mul_sum,← mul_assoc,weighted_probability p s f h]
  simp only [score,Finset.sum_sub_distrib,cell_sum,← Finset.sum_div]
  rw [mul_sub,mul_sub,mulsum]
  linarith only [chain]

omit [DecidableEq X] in
theorem posterior_univ [Fintype X] (hs : ∑ x, p x=1) :
    posterior p hp ρ Finset.univ = DensityMatrix.mixture p hp hs ρ := by
  have m : mass p Finset.univ=1 := hs
  have h := weighted_posterior p hp ρ Finset.univ
  rw [m,Complex.ofReal_one,one_smul] at h
  exact DensityMatrix.ext h

end Nonadditivity.PosteriorEntropy

end

/-! Physical entropy and error costs of each query on a posterior ensemble. -/
noncomputable section
namespace Nonadditivity.TreeNodes
open Entropy Channels TreeBudget PosteriorEntropy
open scoped Matrix ComplexOrder MatrixOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype d] [DecidableEq d] [Nonempty d]
variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)







omit [DecidableEq X] in
theorem zero_score (s : Finset X) (h : mass p s = 0) : score p hp ρ s = 0 := by
  have z (x) (hx : x ∈ s) : p x = 0 := by
    have h' : p x ≤ mass p s := Finset.single_le_sum (f:=p) (fun y _ => hp y) hx
    rw [h] at h'
    exact le_antisymm h' (hp x)
  simp only [score,weightedEntropy,h,zero_mul, zero_sub]
  rw [Finset.sum_eq_zero (fun x hx => by rw [z x hx, zero_mul]),
    Finset.sum_eq_zero (fun x hx => by rw [z x hx, zero_mul])]
  ring

omit [DecidableEq X] in
theorem singleton_score (x : X) : score p hp ρ {x} = 0 := by
  by_cases z : p x = 0
  · exact zero_score p hp ρ _ (by simp [mass,z])
  have h := weighted_posterior p hp ρ {x}
  simp only [mass, Finset.sum_singleton] at h
  have heq := smul_right_injective (Matrix d d ℂ) (show (p x:ℂ) ≠ 0 by exact_mod_cast z) h
  simp [score, weightedEntropy, mass, DensityMatrix.ext heq]



end Nonadditivity.TreeNodes

end

/-! Conditioning on prefixes of blocks for the independent-row argument.
All conditional states are barycentres of the same ensemble. -/

open Nonadditivity
open Entropy Finset TreeBudget PosteriorEntropy
open scoped Classical MatrixOrder ComplexOrder

variable {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]

omit [DecidableEq X] in

theorem solution {n : ℕ} (V : Fin n → Type*) [∀ j,Fintype (V j)]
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
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x,w x*(ρ x).vonNeumann := by
  let D (s : Finset X) := score w hw ρ s + (1/3 - 0.424) * weightedEntropy w s
  have zero (s : Finset X) (h : mass w s = 0) : D s = 0 := by
    have hz (x) (hx : x ∈ s) : w x = 0 := le_antisymm
      (h ▸ (single_le_sum (f := w) (fun y _ => hw y) hx : w x ≤ mass w s)) (hw x)
    have wz : weightedEntropy w s = 0 := by
      simp only [weightedEntropy, h, zero_mul]
      rw [sum_eq_zero (fun x hx => by rw [hz x hx, zero_mul]),sub_self]
    simp [D,TreeNodes.zero_score w hw ρ s h,wz]
  have leaf (s : Finset X) (h : s.card ≤ 1) : 0 ≤ D s := by
    rcases s.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · exact (zero s (by simp [he,mass])).ge
    · have single : s = {x} := Finset.Subset.antisymm
          (fun y hy => mem_singleton.mpr ((card_le_one.mp h) y hy x hx)) (singleton_subset_iff.mpr hx)
      simp [single,D,TreeNodes.singleton_score,weightedEntropy,mass]
  have node (j : Fin n) (s : Finset X) :
      (∑ y,D (cell s (f j) y)) - (∑ x ∈ s,w x*cost j x) ≤ D s := by
    by_cases h : 0 < mass w s
    · have chain := score_chain w hw ρ s (f j) h
      have entropy := entropy_chain w s (f j) h
      have info := localBound j s h
      simp only [D,sum_add_distrib,← mul_sum]
      nlinarith only [chain,info,entropy]
    · have z : mass w s = 0 := le_antisymm (le_of_not_gt h) (sum_nonneg fun x _ => hw x)
      have cz (y : V j) : mass w (cell s (f j) y) = 0 :=
        le_antisymm (z ▸ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hw x) :
          mass w (cell s (f j) y) ≤ mass w s)) (sum_nonneg fun x _ => hw x)
      have wz (x) (hx : x ∈ s) : w x = 0 := le_antisymm
        (z ▸ (single_le_sum (f := w) (fun y _ => hw y) hx : w x ≤ mass w s)) (hw x)
      have free : (∑ x ∈ s,w x*cost j x) = 0 := sum_eq_zero fun x hx => by rw [wz x hx,zero_mul]
      simp only [zero _ z,fun y => zero _ (cz y),sum_const_zero,free,sub_zero,le_refl]
  have total := BlockRecovery.sum_questions D leaf n V f (fun j x => w x*cost j x) node
    univ (fun x _ y _ => inj x y)
  have norm : mass w univ = 1 := hs
  have wentropy : weightedEntropy w univ = shannon w := by simp [weightedEntropy,norm,shannon]
  simp only [D,score,norm,one_mul,posterior_univ w hw ρ hs,wentropy,← mul_sum] at total
  linarith only [total]
