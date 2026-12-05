-- Prove2me | solution 1 for Nonadditivity.SMBinWidth.clipped_sq
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:04.153103+00:00
-- url     : https://prove2.me/submissions/d4a8380d-9349-407c-b2a9-a574c933e8a9

import Definitions.hex_a8.hex_05.Def_CapacityGap_SMBinWidth
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Explicit spectral-bin width in bits for the single-coordinate test of SM Lemma S9. -/
noncomputable section
namespace Nonadditivity.SMBinWidth



private theorem quadratic_bound {x : ℝ} (hx : -1 ≤ x) : x^2 ≤ 25 * defect x := by
  let a := Real.log 2 / 2
  let y := a*x
  have ha : (0.345 : ℝ) ≤ a := by dsimp [a]; linarith [Real.log_two_gt_d9]
  have ha' : a ≤ 0.35 := by dsimp [a]; linarith [Real.log_two_lt_d9]
  have hy : -0.35 ≤ y := by dsimp [y]; nlinarith [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ x+1 by linarith)]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1+y/4 by linarith)
    (show 1+y/4 ≤ Real.exp (y/4) by linarith only [Real.add_one_le_exp (y/4)]) 4
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  rw [show (4:ℝ)*(y/4) = y by ring] at hpow
  have quad : (0.35:ℝ)*y^2 ≤ Real.exp y-1-y := by
    nlinarith only [hpow, mul_nonneg (show 0 ≤ y+0.35 by linarith) (sq_nonneg y), sq_nonneg (y^2)]
  have hcoeff : 1 ≤ 25*(0.35:ℝ)*a^2 := by nlinarith [sq_nonneg (a-0.345)]
  change x^2 ≤ 25*(Real.exp (Real.log 2*x/2)-1-Real.log 2*x/2)
  rw [show Real.log 2*x/2 = y by dsimp [y,a]; ring]
  have := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg x)
  dsimp [y] at quad ⊢
  nlinarith only [quad, this]









open Affinity Entropy
open scoped MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]











end Nonadditivity.SMBinWidth

end

/-! Explicit spectral-bin width in bits for the single-coordinate test of SM Lemma S9. -/

open Nonadditivity
open Nonadditivity.SMBinWidth

theorem solution (x : ℝ) : (min |x| 1)^2 ≤ 25 * defect x := by
  by_cases hx : -1 ≤ x
  · exact (pow_le_pow_left₀ (le_min (abs_nonneg x) zero_le_one) (min_le_left ..) 2).trans
      ((sq_abs x).le.trans (quadratic_bound hx))
  have h := quadratic_bound (x := -1) le_rfl
  let v := Real.log 2 * (-1) / 2
  let u := Real.log 2 * x / 2
  have huv : u ≤ v := by
    dsimp [u,v]
    nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      (show 0 ≤ -1-x by linarith)]
  have hv : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp [v]; linarith [Real.log_two_gt_d9])
  have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u-v)) (Real.exp_pos v).le
  rw [← Real.exp_add, show v+(u-v)=u by ring] at H
  change (-1:ℝ)^2 ≤ 25*(Real.exp v-1-v) at h
  change _ ≤ 25*(Real.exp u-1-u)
  rw [min_eq_right (by rw [abs_of_neg (show x < 0 by linarith)]; linarith : (1:ℝ) ≤ |x|)]
  nlinarith only [h,H,mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr huv)]
