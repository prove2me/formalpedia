-- Prove2me | solution 2 for MeasureTheory.eLpNorm_lt_of_integral_sq_lt
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:41:55.554668+00:00
-- url     : https://prove2.me/submissions/a48b5314-71ed-4b06-8250-d62f910f686c

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory
open ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem p2m_l2_sq_helper {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := by
  calc
    (eLpNorm f 2 μ).toReal ^ 2 = ‖hf.toLp f‖ ^ 2 := by
      rw [Lp.norm_toLp]
    _ = inner ℝ (hf.toLp f) (hf.toLp f) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ∫ ω, inner ℝ ((hf.toLp f) ω) ((hf.toLp f) ω) ∂μ := rfl
    _ = ∫ ω, (f ω) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with ω hω
      simp [hω]

theorem solution
    [IsFiniteMeasure μ] {f : Ω → ℝ} {r : ℝ}
    (hf : MemLp f 2 μ) (hr : 0 < r)
    (h : ∫ ω, (f ω) ^ 2 ∂μ < r ^ 2) :
    eLpNorm f 2 μ < ENNReal.ofReal r := by
  have hsq := p2m_l2_sq_helper hf
  have hlt : (eLpNorm f 2 μ).toReal < r := by
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm f 2 μ)]
  apply (ENNReal.toReal_lt_toReal hf.2.ne ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hr.le] using hlt
