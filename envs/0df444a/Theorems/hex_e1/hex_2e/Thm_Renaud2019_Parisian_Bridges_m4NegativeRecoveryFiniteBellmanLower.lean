-- Prove2me | Theorems.hex_e1.hex_2e.Thm_Renaud2019_Parisian_Bridges_m4NegativeRecoveryFiniteBellmanLower
-- name    : Renaud2019.Parisian.Bridges.m4NegativeRecoveryFiniteBellmanLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:08:45.953977+00:00
-- url     : https://prove2.me/theorems/e12e2133-0b65-5cfd-9e29-45620c77e287
-- title:
--   Negative recovery finite bellman lower
-- statement:
--   Each finite-grid zero-start Bellman value may be attained in the negative-start model after recovery, up to arbitrary ε. Exhausting the recoveries gives the full exact stopped-clock multiplier.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Each finite-grid zero-start Bellman value may be attained in the
negative-start model after recovery, up to arbitrary ε. Exhausting the
recoveries gives the full exact stopped-clock multiplier. -/

theorem Renaud2019.Parisian.Bridges.m4NegativeRecoveryFiniteBellmanLower {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (x p q : ℝ) (hx : x ≤ 0) (hp : 0 < p) (hq : 0 ≤ q)
    (h : ℝ≥0) (hh : 0 < h) (n : ℕ) (V : ℕ → ℝ → ℝ≥0∞)
    (hV : ∀ i, Measurable (V i) ∧ Monotone (V i) ∧ ∀ x, V i x ≠ ⊤)
    (hTerm : ∀ z, V n z = 0) :
    let C (i : ℕ) (z : ℝ) := ∫⁻ ω, ENNReal.ofReal (Real.exp
      (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal)) * V (i+1) (z+L.X h ω) ∂P
    (∀ i < n, ∀ z, V i z = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 z), ENNReal.ofReal d+C i (z-d)) →
    killedUpValue L p q x 0 * V 0 0 ≤ optimalValue L p q x := by sorry
