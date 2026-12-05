-- Prove2me | solution 1 for Nonadditivity.SMUniformRows.weighted_transcript_entropy
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:30.836662+00:00
-- url     : https://prove2.me/submissions/b4fecda9-8756-4330-90c6-a655989d72d1

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_b5.hex_de.Thm_Nonadditivity_PosteriorEntropy_entropy_chain
import Theorems.hex_e9.hex_f6.Thm_Nonadditivity_SMUniformRows_freshRow_transcripts
import Theorems.hex_88.hex_62.Thm_Nonadditivity_SMUniformRows_independent_rows_difference
import Theorems.hex_51.hex_81.Thm_Nonadditivity_SMUniformRows_weighted_fiber_entropy

/-! Entropy of the complete answer transcript, conditional on the row tuple. -/

open Nonadditivity
open Nonadditivity.SMUniformRows
open Finset Entropy PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] {q p B : ℕ}

theorem solution (big : 336 ≤ Real.log p) (hp : 1 < p) (hq : 0 < q)
    (cardY : Fintype.card Y = p) (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B)
    (s : Finset X) (hs : s.Nonempty) (ℓ : ℕ) (depth : ∀ j<ℓ,p^j*B*p ≤ s.card) :
    (0.93*Real.log p-Real.log 2)*(1-1/(p:ℝ))*(ℓ:ℝ) ≤
      (∑ r : Fin ℓ → Fin q,shannon (prob (fun _ : X => (1:ℝ)) s (answers f r))) / (q:ℝ)^ℓ := by
  classical
  let C := 0.93*Real.log p-Real.log 2
  let w := fun _ : X => (1:ℝ)
  let H := weightedEntropy w
  have hw (u : Finset X) : TreeBudget.mass w u = u.card := by simp [TreeBudget.mass,w]
  have cpos : 0 ≤ C := by dsimp [C]; linarith only [big,Real.log_two_lt_d9]
  have qpos : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have ppos : 0 < (p:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hp)
  have one (u : Finset X) :
      (∑ _x ∈ u,(C - (0:ℝ))) - C*(B:ℝ) ≤ H u - freshRow f H u := by
    rcases u.eq_empty_or_nonempty with rfl | hu
    · have z : H ∅ = 0 := by simp [H,weightedEntropy,hw]
      change _ ≤ H ∅ - (∑ i,∑ y,H (cell ∅ (f i) y))/q
      simp only [sum_empty,cell,filter_empty,z,sum_const_zero,zero_div,sub_zero,zero_sub]
      exact neg_nonpos.mpr (by positivity)
    have hu' : 0<TreeBudget.mass w u := by rw [hw]; exact Nat.cast_pos.mpr hu.card_pos
    have book (i : Fin q) : H u - (∑ y,H (cell u (f i) y)) =
        TreeBudget.mass w u * shannon (prob w u (f i)) := entropy_chain w u (f i) hu'
    have chain := Finset.sum_congr (s₁ := univ) rfl fun i _ => book i
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,hw] at chain
    have fibers := weighted_fiber_entropy big (by omega) f recovers u
    change C*q*((u.card:ℝ)-B) ≤ (u.card:ℝ)*∑ i,shannon (prob w u (f i)) at fibers
    change _ ≤ H u - (∑ i,∑ y,H (cell u (f i) y))/q
    apply (mul_le_mul_iff_of_pos_right qpos).mp
    simp only [sub_mul,div_mul_cancel₀ _ qpos.ne']
    simp only [sub_zero,sum_const,nsmul_eq_mul]
    linarith only [chain,fibers]
  have small (j : ℕ) (hj : j < ℓ) :
      (Fintype.card Y:ℝ)^j*(C*B) ≤ (C-C*(1-1/(p:ℝ)))*s.card := by
    have bound : (p:ℝ)^j*B*p ≤ s.card := by exact_mod_cast depth j hj
    have scaled := mul_le_mul_of_nonneg_left bound cpos
    rw [cardY]
    apply (mul_le_mul_iff_of_pos_right ppos).mp
    field_simp
    nlinarith only [scaled]
  have raw := independent_rows_difference f hq H (fun _ => 0) C (C*(B:ℝ)) one s ℓ (C*(1-1/(p:ℝ))) small
  have positive : 0 < TreeBudget.mass w s := by rw [hw]; exact Nat.cast_pos.mpr hs.card_pos
  have transcript (r : Fin ℓ → Fin q) (a : Fin ℓ → Y) :
      cell s (answers f r) a = transcriptFiber f s r a := by
    ext x
    simp [cell,answers,transcriptFiber,funext_iff]
  have chain (r : Fin ℓ → Fin q) : H s - (∑ a,H (cell s (answers f r) a)) =
    TreeBudget.mass w s * shannon (prob w s (answers f r)) := entropy_chain w s (answers f r) positive
  have sumChain := Finset.sum_congr (s₁ := univ) rfl fun r _ => chain r
  simp only [transcript,sum_sub_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,hw,←mul_sum] at sumChain
  rw [freshRow_transcripts] at raw
  simp only [sum_const_zero,sub_zero] at raw
  apply (le_div_iff₀ (pow_pos qpos ℓ)).mpr
  apply (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hs.card_pos : 0<(s.card:ℝ))).mp
  have h := (le_div_iff₀ (pow_pos qpos ℓ)).mp (by rw [neg_div]; linarith only [raw] :
    -(∑ r : Fin ℓ → Fin q, ∑ a : Fin ℓ → Y,H (transcriptFiber f s r a)) / (q:ℝ)^ℓ ≥
    (ℓ:ℝ)*((s.card:ℝ)*(C*(1-1/(p:ℝ)))) - H s)
  dsimp [C] at h
  linarith only [h,sumChain]
