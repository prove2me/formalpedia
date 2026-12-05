-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.stationary_ratio_near
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:08.933502+00:00
-- url     : https://prove2.me/submissions/08bcbe9d-be8e-4ff7-b4d8-7b645178f035

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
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

/-! Finite near-contact constants for the original omitted-site tests. -/


open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Entropy Affinity Finset
open scoped Matrix MatrixOrder ComplexOrder

theorem solution {k l x η δ : ℝ} (hk : 0 < k)
    (hl : 1/2 ≤ l) (hl' : l ≤ 0.51) (hx : 0 < x) (hx' : x ≤ 1/8)
    (hη : 0 < η) (ηx : η ≤ x) (kη : k*η ≤ x) (hδ : δ ≤ η*x) :
    k*(-Real.log (1-η)+Real.log 2*δ/(1-l)) / Real.log (1+k*η/(1+((1-l)/l)*η))
      ≤ 1+7*x := by
  let a := 1 + ((1-l)/l)*η
  let L := Real.log (1+k*η/a)
  have lpos : 0 < l := by linarith
  have wpos : 0 < 1-l := by linarith
  have ratio : (1-l)/l ≤ 1 := (div_le_iff₀ lpos).mpr (by linarith)
  have ap : 0 < a := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (div_nonneg wpos.le lpos.le) hη.le)
  have aub : a ≤ 1+η := by
    dsimp [a]; linarith only [mul_le_mul_of_nonneg_right ratio hη.le]
  have lp : 0 < L := Real.log_pos (lt_add_of_pos_right _ (div_pos (mul_pos hk hη) ap))
  have gap : 0 < 1-η := by linarith
  have logbound : -Real.log (1-η) ≤ η*(1+2*η) := by
    have t := Real.log_le_sub_one_of_pos (inv_pos.mpr gap)
    rw [Real.log_inv] at t
    apply t.trans
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ gap]
    nlinarith only [mul_nonneg (sq_nonneg η) (show 0 ≤ 1-2*η by linarith)]
  have delta : Real.log 2*δ/(1-l) ≤ 2*η*x := by
    apply (div_le_iff₀ wpos).mpr
    calc
      _ ≤ Real.log 2*(η*x) := mul_le_mul_of_nonneg_left hδ (Real.log_pos (by norm_num)).le
      _ ≤ 2*η*x*(1-l) := by
        have lt : Real.log 2 ≤ 2*(1-l) := by linarith only [hl',Real.log_two_lt_d9]
        nlinarith only [mul_le_mul_of_nonneg_right lt (mul_nonneg hη.le hx.le)]
  have num : -Real.log (1-η)+Real.log 2*δ/(1-l) ≤ η*(1+4*x) := by
    nlinarith only [delta,logbound,mul_le_mul_of_nonneg_left ηx hη.le]
  have aval : 0 < a+k*η := add_pos ap (mul_pos hk hη)
  have scale : k*η ≤ L*(1+2*x) := by
    have lower := Real.one_sub_inv_le_log_of_pos (show 0 < 1+k*η/a by positivity)
    have eq : 1-(1+k*η/a)⁻¹ = k*η/(a+k*η) := by
      rw [one_add_div ap.ne',inv_div]
      field_simp [aval.ne']; ring
    rw [eq,div_le_iff₀ aval] at lower
    exact lower.trans (mul_le_mul_of_nonneg_left (by linarith only [aub,ηx,kη]) lp.le)
  change k*_ / L ≤ _
  rw [div_le_iff₀ lp]
  calc
    _ ≤ k*(η*(1+4*x)) := mul_le_mul_of_nonneg_left num hk.le
    _ = k*η*(1+4*x) := by ring
    _ ≤ L*(1+2*x)*(1+4*x) := mul_le_mul_of_nonneg_right scale (by positivity)
    _ ≤ (1+7*x)*L := by
      have := mul_nonneg hx.le (show 0 ≤ 1-8*x by linarith only [hx'])
      nlinarith only [mul_nonneg lp.le this]
