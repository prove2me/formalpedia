-- Prove2me | Theorems.hex_e9.hex_9b.Thm_Renaud2019_Parisian_Bridges_recordCashInverseIntegral
-- name    : Renaud2019.Parisian.Bridges.recordCashInverseIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:19:43.888654+00:00
-- url     : https://prove2.me/theorems/e99b789d-11bf-52da-9389-97dcf0e0a890
-- title:
--   Test the actual dividend measure by strict record levels
-- statement:
--   Represent Stieltjes integration as Lebesgue integration over record level under the generalized inverse.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_bb.hex_0d.Thm_Renaud2019_Parisian_Bridges_continuousRecordInverseStieltjes
import Theorems.hex_a0.hex_1b.Thm_Renaud2019_Parisian_Bridges_recordClockJointMeasurable
import Theorems.hex_b6.hex_26.Thm_AvramDividend_Classical_avram_ws01e_b_runningSup_gt_iff_strict_upcrossing_before_horizon
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- From below the barrier, arbitrary nonnegative measurable cash weights
against the exact dividend measure can be integrated in level against the
original Lévy strict record clocks. This is pathwise and includes killed
forever levels and the absence of an initial atom. -/

theorem Renaud2019.Parisian.Bridges.recordCashInverseIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x b : ℝ) (hxb : x ≤ b) (ω : Ω) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    let τ (y : ℝ) := firstUp L 0 (b-x+y) ω
    (∫⁻ s in Ici (0 : ℝ), w s ∂dividendMeasure (barrierStrategy L x b) ω) =
      ∫⁻ y in Ioi (0 : ℝ), if τ y < ⊤ then w (τ y).toReal else 0 := by sorry
