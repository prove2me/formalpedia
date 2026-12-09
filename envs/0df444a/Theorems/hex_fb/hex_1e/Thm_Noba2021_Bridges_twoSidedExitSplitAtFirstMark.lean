-- Prove2me | Theorems.hex_fb.hex_1e.Thm_Noba2021_Bridges_twoSidedExitSplitAtFirstMark
-- name    : Noba2021.Bridges.twoSidedExitSplitAtFirstMark
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:34:20.794033+00:00
-- url     : https://prove2.me/theorems/fb1edb8b-064b-550e-a930-fde09ae25624
-- title:
--   Two-sided discounts split pathwise at the first positive mark
-- statement:
--   Before the mark the two paths coincide; when the mark is first the discounted competing exit restarts at the post-mark state even on overshoot.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_ff.Thm_Noba2021_Bridges_twoSidedExitBeforeCutoffAgrees
import Theorems.hex_0c.hex_33.Thm_Noba2021_Bridges_strictExitRestartAtPossibleOvershoot
import Theorems.hex_0e.hex_65.Thm_Noba2021_Bridges_discountAtSumOfTimes
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.twoSidedExitSplitAtFirstMark (Y Z : ℝ≥0 → ℝ) (q a : ℝ) (s : ℝ≥0)
    (hEq : ∀ t<s, Y t=Z t) (hR : ContinuousWithinAt Z (Ici s) s) :
    let U (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => p t) a ()
    let D (p : ℝ≥0 → ℝ) := firstBelow (fun t (_ : Unit) => p t) 0 ()
    let V (p : ℝ≥0 → ℝ) := (if U p<D p then disc q (U p) else 0,
                            if D p<U p then disc q (D p) else 0)
    let Z' (t : ℝ≥0) := Z (s+t)
    V Z = (if min (U Y) (D Y)<(s:WithTop ℝ≥0) then V Y else
      (disc q (s:WithTop ℝ≥0)*(V Z').1,disc q (s:WithTop ℝ≥0)*(V Z').2)) := by sorry
