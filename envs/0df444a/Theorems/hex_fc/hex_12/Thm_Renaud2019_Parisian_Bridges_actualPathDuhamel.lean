-- Prove2me | Theorems.hex_fc.hex_12.Thm_Renaud2019_Parisian_Bridges_actualPathDuhamel
-- name    : Renaud2019.Parisian.Bridges.actualPathDuhamel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:20:18.463672+00:00
-- url     : https://prove2.me/theorems/fc120a8e-0a66-54db-85a4-39576d811f80
-- title:
--   Actual pathwise passage-discount decomposition
-- statement:
--   Use the shifted payoff identity inside the finite-horizon Duhamel integral; when passage is infinite, all future-to-passage continuation terms vanish.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_7e.hex_4f.Thm_Renaud2019_Parisian_Bridges_shiftedKilledPathPayoff
import Theorems.hex_40.hex_3c.Thm_Renaud2019_Parisian_Bridges_pathOccupationDuhamel
import Theorems.hex_3a.hex_5a.Thm_Renaud2019_Parisian_Bridges_positiveTimeWindowIntegral
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.actualPathDuhamel {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q a x : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : x ≤ a) (w : Ω)
    (G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞) (hmG : Measurable G)
    (hG : ∀ (y : ℝ) (f : ℝ≥0 → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
      let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : a < y+f t), (t : ℝ≥0∞)
      G (y,f) = if T = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-q*T.toReal-p*(volume
          {u : ℝ | 0 < u ∧ u ≤ T.toReal ∧ y+f u.toNNReal < 0}).toReal))) :
    let T := firstUp L x a w
    G (x,fun u => L.X u w) = finiteDiscount (p+q) T +
      ENNReal.ofReal p * (∫⁻ s : ℝ≥0,
        ENNReal.ofReal (Real.exp (-(p+q)*(s:ℝ))) *
        (if (s:ℝ≥0∞) < T ∧ 0 ≤ x+L.X s w then
          G (x+L.X s w, fun u => L.X (s+u) w - L.X s w) else 0)
          ∂positiveTimeLebesgue) := by sorry
