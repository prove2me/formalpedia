-- Prove2me | solution 1 for Nonadditivity.SMFiniteContact.wide_bernoulli_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:24:32.641802+00:00
-- url     : https://prove2.me/submissions/0dad617f-75eb-49cf-ad0e-6d6935a4fae9

import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Finite entropy secants for the narrower density interval of the revised manuscript. -/

open Nonadditivity
open Contact MaskDerivative PhysicalSprinkling

theorem solution {v l : ℝ} (hv : v ∈ Set.Icc 0.45 0.55)
    (hl : l ∈ Set.Icc 0.45 0.55) :
    binaryKL v l / Real.log 2 ≤ 2.92*(v-l)^2 := by
  let domain : Set ℝ := Set.Icc 0.45 0.55
  let c := 2.92 * Real.log 2
  let gap (x : ℝ) := c*(x-l)^2 -
    (x*(Real.log x-Real.log l)+(1-x)*(Real.log (1-x)-Real.log (1-l)))
  let slope (x : ℝ) := 2*c*(x-l) -
    ((Real.log x-Real.log l)-(Real.log (1-x)-Real.log (1-l)))
  have derivGap (x : ℝ) (hx : x ∈ domain) : HasDerivAt gap (slope x) x := by
    have xpos : 0 < x := by linarith [hx.1]
    have ypos : 0 < 1-x := by linarith [hx.2]
    dsimp [gap, slope]
    convert (((hasDerivAt_id x).sub_const l).pow 2 |>.const_mul c).sub
      (((hasDerivAt_id x).mul ((Real.hasDerivAt_log xpos.ne').sub_const _)).add
        (((hasDerivAt_id x).const_sub 1).mul
          ((((hasDerivAt_id x).const_sub 1).log ypos.ne').sub_const _))) using 1
    simp [id]
    field_simp
    ring
  have derivSlope (x : ℝ) (hx : x ∈ domain) :
      HasDerivAt slope (2*c - 1/(x*(1-x))) x := by
    have xpos : 0 < x := by linarith [hx.1]
    have ypos : 0 < 1-x := by linarith [hx.2]
    dsimp [slope]
    convert (((hasDerivAt_id x).sub_const l).const_mul (2*c)).sub
      (((Real.hasDerivAt_log xpos.ne').sub_const _).sub
        ((((hasDerivAt_id x).const_sub 1).log ypos.ne').sub_const _)) using 1
    simp [id]
    field_simp
    ring
  have cv : ConvexOn ℝ domain gap := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x hx => (derivGap x hx).continuousAt.continuousWithinAt)
      (fun x hx => (derivGap x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (derivSlope x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    obtain ⟨lo, hi⟩ := (interior_subset hx : x ∈ domain)
    have bound : 0.2475 ≤ x*(1-x) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by linarith : 0 < x*(1-x))).2
    dsimp [c]
    nlinarith only [mul_nonneg (show 0 ≤ Real.log 2-0.693 by linarith [Real.log_two_gt_d9])
      (show 0 ≤ x*(1-x) by linarith), bound]
  have flat : HasDerivAt gap 0 l := by simpa [slope] using derivGap l hl
  have minGap : gap l ≤ gap v := by
    rcases lt_trichotomy l v with h | rfl | h
    · have tangent := cv.le_slope_of_hasDerivAt hl hv h flat
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at tangent
      linarith
    · rfl
    · have tangent := cv.slope_le_of_hasDerivAt hv hl h flat
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at tangent
      linarith
  have vl : 0 < v := by linarith [hv.1]
  have vr : 0 < 1-v := by linarith [hv.2]
  have ll : 0 < l := by linarith [hl.1]
  have lr : 0 < 1-l := by linarith [hl.2]
  rw [div_le_iff₀ (Real.log_pos one_lt_two), binaryKL, Real.log_div vl.ne' ll.ne',
    Real.log_div vr.ne' lr.ne']
  simp [gap,c] at minGap
  linarith only [minGap]
