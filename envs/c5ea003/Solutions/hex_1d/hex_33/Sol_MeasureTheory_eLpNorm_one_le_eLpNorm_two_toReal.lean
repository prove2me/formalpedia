-- Prove2me | solution 1 for MeasureTheory.eLpNorm_one_le_eLpNorm_two_toReal
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-12-02T15:32:39.671007+00:00
-- url     : https://prove2.me/submissions/1e8d6dec-24d6-4f45-a3df-ccbad3635e8a

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit true


open MeasureTheory
open ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem solution
    [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hL1 : Integrable f μ) (hL2 : MemLp f 2 μ) :
    (∫ ω, |f ω| ∂μ) ≤ (eLpNorm f 2 μ).toReal := by
  -- Step 1: Connect ∫|f| to eLpNorm f 1 μ using norm
  have h_eq : ENNReal.ofReal (∫ ω, |f ω| ∂μ) = eLpNorm f 1 μ := by
    have h_norm : ∫ ω, |f ω| ∂μ = ∫ ω, ‖f ω‖ ∂μ :=
      integral_congr_ae (ae_of_all μ (fun ω => (Real.norm_eq_abs (f ω)).symm))
    rw [h_norm, ofReal_integral_norm_eq_lintegral_enorm hL1]
    exact eLpNorm_one_eq_lintegral_enorm.symm
  -- Step 2: eLpNorm f 1 μ ≤ eLpNorm f 2 μ on probability spaces
  have h_mono : eLpNorm f 1 μ ≤ eLpNorm f 2 μ := by
    have h_ae : AEStronglyMeasurable f μ := hL1.aestronglyMeasurable
    refine eLpNorm_le_eLpNorm_of_exponent_le ?_ h_ae
    norm_num
  -- Step 3: Convert to toReal inequality
  have h_fin : eLpNorm f 2 μ ≠ ⊤ := hL2.eLpNorm_ne_top
  have h_nonneg : 0 ≤ ∫ ω, |f ω| ∂μ := integral_nonneg (fun ω => abs_nonneg _)
  calc (∫ ω, |f ω| ∂μ)
      = (ENNReal.ofReal (∫ ω, |f ω| ∂μ)).toReal := by
        rw [ENNReal.toReal_ofReal h_nonneg]
    _ = (eLpNorm f 1 μ).toReal := by rw [h_eq]
    _ ≤ (eLpNorm f 2 μ).toReal := ENNReal.toReal_mono h_fin h_mono
