-- Prove2me | solution 1 for Nonadditivity.SMFiniteBin.match_from_defect
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:51.603558+00:00
-- url     : https://prove2.me/submissions/0f349eb1-241e-4dba-9051-0bd0c6769c2f

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_ee.hex_90.Thm_Nonadditivity_SMBinWidth_clipped_sq

/-! Averaged finite-query acceptance, with constants uniform in all quantum dimensions. -/
noncomputable section
namespace Nonadditivity.MeanAcceptance
open Affinity Entropy
open scoped Matrix ComplexOrder MatrixOrder
variable {I : Type*} [Fintype I]

/-- Jensen for the square-root penalty in gentle measurement, including
zero-rejection outcomes and zero-mass queries. -/
theorem sqrt_mean (w δ : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i≤1)
    (hδ : ∀ i,0 ≤ δ i) : (∑ i,w i*Real.sqrt (δ i)) ≤ Real.sqrt (∑ i,w i*δ i) := by
  let m := ∑ i,w i*Real.sqrt (δ i)
  have var := Finset.sum_nonneg (s:=Finset.univ) fun i _ => mul_nonneg (hw i) (sq_nonneg (Real.sqrt (δ i)-m))
  have terms (i : I) : w i*(Real.sqrt (δ i)-m)^2 = w i*δ i - (w i*Real.sqrt (δ i))*(2*m) + w i*m^2 := by
    rw [sub_sq',Real.sq_sqrt (hδ i)]
    ring
  simp only [terms,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul] at var
  apply Real.le_sqrt_of_sq_le
  change m^2≤_
  change 0 ≤ _ - m*(2*m) + (∑ i,w i)*m^2 at var
  linarith only [var,mul_le_mul_of_nonneg_right hs (sq_nonneg m)]









end Nonadditivity.MeanAcceptance

end

/-! Finite single-coordinate tests on the original mask, in bits. -/

open Nonadditivity
open Nonadditivity.SMFiniteBin
open Affinity Entropy Channels SMBinWidth
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution {I : Type*} [Fintype I] (w ξ : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) :
    max (1 - 5*Real.sqrt (∑ i, w i * defect (ξ i)) / ω) 0 ≤
      ∑ i, w i * max (1 - |ξ i|/ω) 0 := by
  let φ := fun i => defect (ξ i)
  have nonneg (i : I) : 0 ≤ φ i := by have := clipped_sq (ξ i); dsimp [φ]; nlinarith only [this, sq_nonneg (min |ξ i| 1)]
  have each (i : I) : 1-5*Real.sqrt (φ i)/ω ≤ max (1-|ξ i|/ω) 0 := by
    have clipped : min |ξ i| 1 ≤ 5*Real.sqrt (φ i) := by
      nlinarith only [clipped_sq (ξ i), Real.sq_sqrt (nonneg i), Real.sqrt_nonneg (φ i),
        le_min (abs_nonneg (ξ i)) zero_le_one, sq_nonneg (5*Real.sqrt (φ i) + min |ξ i| 1)]
    by_cases small : |ξ i| ≤ 1
    · apply le_trans _ (le_max_left ..)
      apply sub_le_sub_left (div_le_div_of_nonneg_right _ hω.le)
      simpa only [min_eq_left small] using clipped
    · apply le_trans _ (le_max_right ..)
      rw [sub_nonpos, le_div_iff₀ hω, one_mul]
      exact hω1.trans ((min_eq_right (le_of_not_ge small)) ▸ clipped)
  have pos : 0 ≤ ∑ i, w i * max (1-|ξ i|/ω) 0 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (le_max_right ..)
  refine max_le ?_ pos
  have lower := Finset.sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (each i) (hw i)
  have term (i : I) : w i*(1-5*Real.sqrt (φ i)/ω) = w i - (5/ω)*(w i*Real.sqrt (φ i)) := by ring
  simp only [term, Finset.sum_sub_distrib, ←Finset.mul_sum, hn] at lower
  have jensen := MeanAcceptance.sqrt_mean w φ hw hn.le nonneg
  have scaled := mul_le_mul_of_nonneg_left jensen (div_nonneg (by norm_num : (0:ℝ)≤5) hω.le)
  dsimp only [φ] at lower scaled
  rw [show 5*Real.sqrt (∑ i, w i * defect (ξ i))/ω = (5/ω)*Real.sqrt (∑ i, w i * defect (ξ i)) by ring]
  linarith only [lower, scaled]
