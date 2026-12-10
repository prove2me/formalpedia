-- Prove2me | Theorems.hex_f1.hex_59.Thm_Mata2024_Bridges_switchWeightedConditionalCost
-- name    : Mata2024.Bridges.switchWeightedConditionalCost
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:44:58.013048+00:00
-- url     : https://prove2.me/theorems/f159779a-4ea0-58ee-9cd4-2a53d3dcc382
-- title:
--   Integrate independently over each regime leg
-- statement:
--   For a fixed state transition, a weighted nonnegative cost on that leg disintegrates into the independent driver expectation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.switchWeightedConditionalCost {Ω E A : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSpace A] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j k : E) (n : ℕ) (a : ℝ) (Y : Ω → A) (hY : Measurable Y)
    (hI : IndepFun Y (fun ω => (fun l => S.state l ω, fun l => S.hold l ω)) (S.Pmap i))
    (g : ℝ≥0 × A → ℝ≥0∞) (hg : Measurable g) :
    let P := S.Pmap i
    let B := {ω : Ω | S.state n ω = j ∧ S.state (n+1) ω = k}
    let W ω := ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
    (∫⁻ ω in B, W ω * g (S.hold n ω,Y ω) ∂P) =
      ∫⁻ ω in B, W ω * (∫⁻ y, g (S.hold n ω,y) ∂P.map Y) ∂P := by sorry
