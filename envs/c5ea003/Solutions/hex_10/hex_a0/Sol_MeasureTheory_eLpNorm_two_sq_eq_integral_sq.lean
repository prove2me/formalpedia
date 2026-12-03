-- Prove2me | solution 1 for MeasureTheory.eLpNorm_two_sq_eq_integral_sq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:41:28.975745+00:00
-- url     : https://prove2.me/submissions/02e6b42f-da6d-4e26-915a-a4e1b329fb99

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory
open ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 2 μ) :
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
