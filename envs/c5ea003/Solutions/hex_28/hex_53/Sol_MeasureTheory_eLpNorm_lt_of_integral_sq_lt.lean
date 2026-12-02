-- Prove2me | solution 1 for MeasureTheory.eLpNorm_lt_of_integral_sq_lt
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-12-02T15:41:14.142737+00:00
-- url     : https://prove2.me/submissions/9874d585-90d2-4874-af3b-ec30d92b60da
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Theorems.hex_10.hex_a0.Thm_MeasureTheory_eLpNorm_two_sq_eq_integral_sq

set_option autoImplicit true


open MeasureTheory
open ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem solution
    [IsFiniteMeasure μ] {f : Ω → ℝ} {r : ℝ}
    (hf : MemLp f 2 μ) (hr : 0 < r)
    (h : ∫ ω, (f ω) ^ 2 ∂μ < r ^ 2) :
    eLpNorm f 2 μ < ENNReal.ofReal r := by
  -- Strategy: Use eLpNorm² = ∫ f² and take square roots
  -- eLpNorm f 2 μ < r  ⟺  (eLpNorm f 2 μ)² < r²  ⟺  ∫ f² < r²

  have h_eq : (eLpNorm f 2 μ).toReal ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ :=
    eLpNorm_two_sq_eq_integral_sq hf

  -- From ∫ f² < r², get (eLpNorm f 2 μ).toReal² < r²
  have h_toReal_sq_lt : (eLpNorm f 2 μ).toReal ^ 2 < r ^ 2 := by
    rw [h_eq]; exact h

  -- Take square roots: (eLpNorm f 2 μ).toReal < r
  have h_toReal_lt : (eLpNorm f 2 μ).toReal < r := by
    -- Use abs_lt_of_sq_lt_sq: x² < r² and 0 ≤ r → |x| < r
    have := abs_lt_of_sq_lt_sq h_toReal_sq_lt (le_of_lt hr)
    rwa [abs_of_nonneg ENNReal.toReal_nonneg] at this

  -- Convert back to ENNReal
  -- Use that eLpNorm f 2 μ < ∞ (since f ∈ MemLp), so toReal is order-preserving
  have h_lt_top : eLpNorm f 2 μ < ∞ := hf.2
  rw [← ENNReal.ofReal_toReal (ne_of_lt h_lt_top)]
  exact ENNReal.ofReal_lt_ofReal_iff hr |>.mpr h_toReal_lt
