-- Prove2me | Theorems.hex_f6.hex_77.Thm_Mata2024_Bridges_weightedHoldReward
-- name    : Mata2024.Bridges.weightedHoldReward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:43:31.016619+00:00
-- url     : https://prove2.me/theorems/f677aa0a-9328-5f85-bf33-5e8235444748
-- title:
--   Discounted holding-law identity for arbitrary measurable rewards
-- statement:
--   Conditional on the current regime and destination, any nonnegative measurable hold reward uses the exponential law and transition weight.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.weightedHoldReward {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j l : E) (hjl : j ≠ l) (n : ℕ) (a : ℝ) (ψ : ℝ → ℝ≥0∞) (hψ : Measurable ψ) :
    let P := S.Pmap i
    let B : Set Ω := {ω | S.state n ω = j}
    let C : Set Ω := {ω | S.state (n+1) ω = l}
    let c := ENNReal.ofReal (S.rate j l / exitRate S j)
    (∫⁻ ω in B ∩ C, ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ))) * ψ (S.hold n ω : ℝ) ∂P) =
      c * (∫⁻ ω in B, ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ))) ∂P) *
        ∫⁻ t, ψ t ∂expMeasure (exitRate S j) := by sorry
