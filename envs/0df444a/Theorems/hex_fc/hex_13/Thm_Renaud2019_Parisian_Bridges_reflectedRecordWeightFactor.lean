-- Prove2me | Theorems.hex_fc.hex_13.Thm_Renaud2019_Parisian_Bridges_reflectedRecordWeightFactor
-- name    : Renaud2019.Parisian.Bridges.reflectedRecordWeightFactor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:34:17.9918+00:00
-- url     : https://prove2.me/theorems/fc133a12-c526-5f4c-af15-e1f3501c8985
-- title:
--   The next reflected record discount factors pathwise through the earlier record
-- statement:
--   After the earlier attained record the reserve is driven by the reflected shifted increments. Accounting time and negative occupation add.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_56.hex_6c.Thm_Renaud2019_Parisian_Bridges_finiteRecordClockShift
import Theorems.hex_80.hex_7f.Thm_Renaud2019_Parisian_Bridges_barrierReserveGeometry
import Theorems.hex_ed.hex_89.Thm_Renaud2019_Parisian_Bridges_shiftedNegativeOccupation
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- At each attained record past the barrier, the realised discount to
the next record is the past discount times the reflected shifted reward. -/

theorem Renaud2019.Parisian.Bridges.reflectedRecordWeightFactor {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q b x a h : ℝ) (hxb : x ≤ b) (ha : b-x ≤ a) (hh : 0 ≤ h)
    (G : (ℝ≥0 → ℝ) → ℝ≥0∞)
    (hG : ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (range (fun s : Icc (0 : ℝ≥0) t => f s.1))) →
      let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : h < f t), (t : ℝ≥0∞)
      G f = if T = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-q*T.toReal-p*(volume
          {s : ℝ | 0 < s ∧ s ≤ T.toReal ∧
            b+f s.toNNReal-(⨆ u : Icc (0 : ℝ≥0) s.toNNReal, f u.1) < 0}).toReal))) :
    let U := riskProcess L x (barrierStrategy L x b)
    let w (t : ℝ≥0) (ω : Ω) := ENNReal.ofReal
      (Real.exp (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
    ∀ ω : Ω,
      (if firstUp L 0 (a+h) ω < ⊤ then w (firstUp L 0 (a+h) ω).toNNReal ω else 0) =
      if firstUp L 0 a ω < ⊤ then w (firstUp L 0 a ω).toNNReal ω *
        G (fun u => L.X ((firstUp L 0 a ω).toNNReal+u) ω - L.X (firstUp L 0 a ω).toNNReal ω)
      else 0 := by sorry
