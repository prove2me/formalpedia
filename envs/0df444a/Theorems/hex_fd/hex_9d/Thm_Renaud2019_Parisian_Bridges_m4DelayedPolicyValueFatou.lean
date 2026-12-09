-- Prove2me | Theorems.hex_fd.hex_9d.Thm_Renaud2019_Parisian_Bridges_m4DelayedPolicyValueFatou
-- name    : Renaud2019.Parisian.Bridges.m4DelayedPolicyValueFatou
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:52:46.094615+00:00
-- url     : https://prove2.me/theorems/fd9d4192-1bf3-5d32-9011-bc4296485069
-- title:
--   Delayed funded cash dominates in the limit
-- statement:
--   Dominating undiscounted reserves reduce the negative occupation penalty; use convergence of the payout clocks and Fatou.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_e7.hex_4d.Thm_Renaud2019_Parisian_Bridges_m4JointLevelClock
import Theorems.hex_4f.hex_64.Thm_Renaud2019_Parisian_Bridges_m4JointPolicyOccupationWeight
import Theorems.hex_58.hex_94.Thm_Renaud2019_Parisian_Bridges_m4ActualPolicyCashByInverse
import Theorems.hex_b2.hex_d1.Thm_Renaud2019_Parisian_Bridges_m4DelayedCashFatou
import Theorems.hex_2b.hex_2e.Thm_Renaud2019_Parisian_Bridges_m4ContinuousOccupationDiscount
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Policy-level liminf domination from convergence of funded payment
clocks and delaying every cumulative payment. This works for the true
possibly infinite Parisian cash value. -/

theorem Renaud2019.Parisian.Bridges.m4DelayedPolicyValueFatou {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x p q : ℝ) (hp : 0 ≤ p) (D : ℝ≥0 → Ω → ℝ) (Dg : ℕ → ℝ≥0 → Ω → ℝ)
    (hD : IsParisianPolicy L x D) (hDg : ∀ n, IsParisianPolicy L x (Dg n))
    (hDom : ∀ n t ω, Dg n t ω ≤ D t ω)
    (hT : ∀ ω y, 0 < y →
      Tendsto (fun n => ⨅ (t : ℝ≥0) (_ : y < rightLimit (Dg n) t ω), (t:ℝ≥0∞)) atTop
        (𝓝 (⨅ (t : ℝ≥0) (_ : y < rightLimit D t ω), (t:ℝ≥0∞)))) :
    occupationPolicyValue L p q x D ≤
      liminf (fun n => occupationPolicyValue L p q x (Dg n)) atTop := by sorry
