-- Prove2me | solution 1 for Nonadditivity.SMRows.weighted_block_of_word
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:29.419901+00:00
-- url     : https://prove2.me/submissions/0e922257-32ab-4a12-b7d9-a1e4d4537414

import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_09.hex_76.Thm_Nonadditivity_PosteriorEntropy_weighted_posterior
import Theorems.hex_62.hex_5d.Thm_Nonadditivity_SMRows_weighted_prefix_information

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/








/-!
# Concrete state expectations and the adjoint-to-purity bridge

The norm on matrices in this file is the Euclidean operator norm. The
Hilbert--Schmidt length is defined by the actual matrix trace, independently
of the operator norm instance. The state expectation bound is proved from
positive semidefiniteness and trace normalization.
-/

noncomputable section

namespace Nonadditivity.AdjointPurity

open Nonadditivity.Entropy
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]



































end Nonadditivity.AdjointPurity

end

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]






































theorem trace_mono (A : Mat d) (hA : A.PosSemidef) {B C : Mat d}
    (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have htr := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg hA (Matrix.le_iff.mp h))).1
  change 0 ≤ (A*(C-B)).trace.re at htr
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using htr


























end Nonadditivity.Affinity

end

/-! Exact chain rule and error bookkeeping at each node of a cq word
ensemble, including answers of probability zero. -/
noncomputable section
namespace Nonadditivity.PosteriorEntropy
open Entropy Channels TreeBudget
open scoped Matrix ComplexOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype d] [DecidableEq d] [Nonempty d]





variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)











omit [DecidableEq X] in
theorem average_children (s : Finset X) (f : X → Y) (h : 0 < mass p s) :
    DensityMatrix.mixture (prob p s f) (prob_pos p hp s f) (prob_sum p s f h)
      (fun y => posterior p hp ρ (cell s f y)) = posterior p hp ρ s := by
  apply DensityMatrix.ext
  apply (smul_right_injective (Matrix d d ℂ) (show (mass p s:ℂ) ≠ 0 by exact_mod_cast h.ne'))
  simp only [DensityMatrix.mixture_matrix, Finset.smul_sum, smul_smul]
  have mul (y : Y) : (mass p s : ℂ) * (prob p s f y : ℂ) = mass p (cell s f y) := by
    rw [prob, Complex.ofReal_div]
    field_simp [show (mass p s : ℂ) ≠ 0 by exact_mod_cast h.ne']
  simp only [mul, weighted_posterior, cell_sum]





omit [DecidableEq X] [Fintype Y] in
theorem weighted_probability (s : Finset X) (f : X → Y) (h : 0 < mass p s) (y : Y) :
    mass p s * prob p s f y = mass p (cell s f y) := by
  unfold prob
  field_simp [h.ne']







end Nonadditivity.PosteriorEntropy

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/






/-!
# Entropy monotonicity under diagonal pinching

These statements concern genuine finite complex density matrices and their
spectrally defined von Neumann entropy. The pinching inequality is derived
from the spectral theorem, unitarity, and scalar Jensen's inequality; it is
not supplied as a hypothesis.
-/

namespace Nonadditivity.EntropyMixtures

open scoped BigOperators ComplexOrder ComplexConjugate Matrix
open Nonadditivity.Entropy

noncomputable section















































end

end Nonadditivity.EntropyMixtures

/-! Physical entropy and error costs of each query on a posterior ensemble. -/
noncomputable section
namespace Nonadditivity.TreeNodes
open Entropy Channels TreeBudget PosteriorEntropy
open scoped Matrix ComplexOrder MatrixOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype d] [DecidableEq d] [Nonempty d]
variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)

omit [DecidableEq X] in
theorem weighted_accept (s : Finset X) (E : Matrix d d ℂ) :
    mass p s * ((posterior p hp ρ s).matrix * E).trace.re =
      ∑ x ∈ s, p x * ((ρ x).matrix * E).trace.re := by
  have h := congrArg (fun A : Matrix d d ℂ => (A*E).trace.re) (weighted_posterior p hp ρ s)
  simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h

omit [DecidableEq X] [AddCommGroup Y] in
theorem weighted_error (s : Finset X) (f : X → Y) (E : Y → Matrix d d ℂ) (h : 0 < mass p s) :
    mass p s * (∑ y, prob p s f y * (1-((posterior p hp ρ (cell s f y)).matrix*E y).trace.re)) =
      ∑ x ∈ s, p x * (1-((ρ x).matrix*E (f x)).trace.re) := by
  simp only [Finset.mul_sum,← mul_assoc,weighted_probability p s f h,mul_sub,mul_one,
    weighted_accept,Finset.sum_sub_distrib]
  have total : (∑ y, mass p (cell s f y)) = mass p s := cell_sum s f p
  rw [total]
  congr 1
  rw [← cell_sum s f (fun x => p x*((ρ x).matrix*E (f x)).trace.re)]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => by
    rw [(Finset.mem_filter.mp hx).2]









end Nonadditivity.TreeNodes

end

/-! Summing actual cq conditional information for separate channel uses.
The word coordinates can have different finite alphabets in different
uses, and their joint law is arbitrary. -/
noncomputable section
namespace Nonadditivity.BlockRecovery
open Finset Entropy TreeBudget PosteriorEntropy
open scoped Matrix MatrixOrder ComplexOrder
variable {X : Type*} [DecidableEq X]



variable {K V d : Type*} [Fintype V] [DecidableEq V]
    [Fintype d] [DecidableEq d] [Nonempty d]

omit [DecidableEq X] in
/-- At a block node, conditioning the original word states on block labels
preserves each measured row's total Born error. -/
theorem posterior_test_error (p : X → ℝ) (hp : ∀ x,0≤p x) (ρ : X → DensityMatrix d)
    (s : Finset X) (f : X → V) (g : V → K) (E : K → Matrix d d ℂ) (h : 0<mass p s) :
    mass p s * (∑ v, prob p s f v * (1-((posterior p hp ρ (cell s f v)).matrix*E (g v)).trace.re)) =
        ∑ x ∈ s, p x*(1-((ρ x).matrix*E (g (f x))).trace.re) :=
  TreeNodes.weighted_error p hp ρ s f (fun v => E (g v)) h


end Nonadditivity.BlockRecovery

end

/-! Conditioning on prefixes of blocks for the independent-row argument.
All conditional states are barycentres of the same ensemble. -/

namespace Nonadditivity.SMRows
open Entropy Finset TreeBudget PosteriorEntropy
open scoped Classical MatrixOrder ComplexOrder

variable {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]



end Nonadditivity.SMRows

open Nonadditivity
open Nonadditivity.SMRows
open Entropy Finset TreeBudget PosteriorEntropy
open scoped Classical MatrixOrder ComplexOrder

theorem solution {p m n B : ℕ} [Fact p.Prime] {t : ℝ}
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
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x,w x*(ρ x).vonNeumann := by
  let L := Real.log (p:ℝ)
  let A := 0.424*(Real.log (1+(m:ℝ)*L)+Real.log (B:ℝ)+L)
  let e (j : Fin n) (i : Fin (q j)) (x : X) := 1-((ρ x).matrix*E j i (g j i (f j x))).trace.re
  let cost (j : Fin n) (x : X) := A + (if j∈reg then 0 else 0.424*m*L) + (1.07*t*answerCost)*∑ i,e j i x
  have Lpos : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have Ap : 0 ≤ A := by
    have a : 0 ≤ Real.log (1+(m:ℝ)*L)  := Real.log_nonneg (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) Lpos])
    have b' : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg (by
      have pos : (1:ℝ) ≤ B := by exact_mod_cast hB
      linarith)
    dsimp [A]; positivity
  have ep (j i x) : 0 ≤ e j i x := by
    have z := Affinity.trace_mono _ (ρ x).positive (h₁ j i (g j i (f j x)))
    simpa [e, (ρ x).normalized] using sub_nonneg.mpr z
  have localBound (j : Fin n) (s : Finset X) (positive : 0 < mass w s) := by
    let v := prob w s (f j)
    let σ (y) := posterior w hw ρ (cell s (f j) y)
    have hsum := prob_sum w s (f j) positive
    have hpos := prob_pos w hw s (f j)
    have avg := average_children w hw ρ s (f j) positive
    have C : (∑ x ∈ s,w x * cost j x) =
        mass w s * (A+(if j∈reg then 0 else 0.424*m*L)) +
        (1.07*t*answerCost) * ∑ i, ∑ x ∈ s,w x * e j i x := by
      simp only [cost,mul_add,sum_add_distrib,← sum_mul,mass]
      congr 1
      rw [sum_comm (s:=univ) (t:=s)]
      simp only [mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro i _
      ring
    have charge := mul_nonneg (show 0≤1.07*t*answerCost by positivity)
      (sum_nonneg (s:=univ) (fun i _ => sum_nonneg (s:=s) fun x _ => mul_nonneg (hw x) (ep j i x)))
    by_cases hj : j∈reg
    · have info := singleBlock j hj v hpos hsum σ
      change (DensityMatrix.mixture v hpos hsum σ) = posterior w hw ρ s at avg
      rw [avg] at info
      have scale := mul_le_mul_of_nonneg_left info positive.le
      let err := ∑ i, ∑ x ∈ s,w x*e j i x
      have errpos : 0≤err := sum_nonneg fun i _ => sum_nonneg fun x _ => mul_nonneg (hw x) (ep j i x)
      have book : mass w s * (∑ i,∑ y,v y*(1-((σ y).matrix*E j i (g j i y)).trace.re)) = err := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => BlockRecovery.posterior_test_error w hw ρ s (f j) (g j i) (E j i) positive
      have coef : (b j : ℝ)*answerCost/q j ≤ 1.07*t*answerCost := (div_le_iff₀ (Nat.cast_pos.mpr (hq j hj))).mpr (by
        have z := mul_le_mul_of_nonneg_right (ratio j hj) hcost
        linarith only [z])
      have logBound : Real.log (1+(b j:ℝ)*L) ≤ Real.log (1+(m:ℝ)*L) := by
        apply Real.log_le_log (by positivity)
        gcongr
        exact hb j
      have extra := mul_le_mul_of_nonneg_left logBound positive.le
      have errCost := mul_le_mul_of_nonneg_right coef errpos
      have final : mass w s*(0.424*shannon v -
          ((posterior w hw ρ s).vonNeumann - ∑ y,v y*(σ y).vonNeumann)) ≤ ∑ x ∈ s,w x*cost j x := by
        rw [C,if_pos hj,add_zero]
        change _ ≤ mass w s*A + (1.07*t*answerCost)*err
        change mass w s*(0.424*(shannon v - Real.log (1+(b j:ℝ)*L) - Real.log (B:ℝ) - L) -
          ((b j:ℝ)*answerCost/q j)*(∑ i, ∑ y,v y*(1-((σ y).matrix*E j i (g j i y)).trace.re))) ≤ _ at scale
        rw [mul_sub, mul_left_comm (mass w s) ((b j:ℝ)*answerCost/q j),book] at scale
        dsimp only [A]
        linarith only [scale,extra,errCost]
      exact final
    · have cardinal : Real.log (Fintype.card (Fin (b j) → ZMod p)) ≤ (m:ℝ)*L := by
        simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Real.log_pow]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb j) Lpos
      have ent := (shannon_le_log_card v hpos hsum).trans cardinal
      have conc := EntropyMixtures.densityMatrix_mixture_entropy_concave v hpos hsum σ
      change DensityMatrix.mixture v hpos hsum σ = posterior w hw ρ s at avg
      rw [avg] at conc
      have final : mass w s*(0.424*shannon v -
          ((posterior w hw ρ s).vonNeumann - ∑ y,v y*(σ y).vonNeumann)) ≤ ∑ x ∈ s,w x*cost j x := by
        rw [C,if_neg hj]
        linarith only [mul_le_mul_of_nonneg_left ent positive.le,
          mul_le_mul_of_nonneg_left conc positive.le,mul_nonneg positive.le Ap,charge]
      exact final
  have full := weighted_prefix_information (fun j => Fin (b j) → ZMod p) f inj w hw hs ρ cost localBound
  have counts : (∑ j : Fin n, if j∈reg then (0:ℝ) else 0.424*m*L) = (regᶜ.card:ℝ)*(0.424*m*L) := by
    calc
      _ = ∑ j : Fin n, if j∈regᶜ then 0.424*m*L else 0 := by simp only [mem_compl,ite_not]
      _ = _ := by
        rw [← sum_filter, show univ.filter (fun j => j∈regᶜ) = regᶜ from by ext; simp]
        simp
  have totalCost : (∑ x,w x*∑ j,cost j x) =
      (n:ℝ)*A+(regᶜ.card:ℝ)*(0.424*m*L)+(1.07*t*answerCost)*(∑ j,∑ i,∑ x,w x*e j i x) := by
    simp only [cost,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,counts,
      mul_add,← sum_mul,hs,one_mul]
    congr 1
    simp only [mul_sum]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun x j => ∑ i,w x*(1.07*t*answerCost*e j i x))]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    ring
  rw [totalCost] at full
  change 0.424*shannon w - ((n:ℝ)*A+(regᶜ.card:ℝ)*(0.424*m*L)) -
    1.07*t*answerCost*(∑ j,∑ i,∑ x,w x*e j i x) ≤ _
  linarith only [full]
