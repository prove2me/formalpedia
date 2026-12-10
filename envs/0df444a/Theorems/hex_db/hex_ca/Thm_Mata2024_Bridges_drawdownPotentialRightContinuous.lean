-- Prove2me | Theorems.hex_db.hex_ca.Thm_Mata2024_Bridges_drawdownPotentialRightContinuous
-- name    : Mata2024.Bridges.drawdownPotentialRightContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:16:29.785129+00:00
-- url     : https://prove2.me/theorems/dbcae948-3e08-56ce-8383-e57878c34ea6
-- title:
--   Right continuity of the shifted drawdown potential
-- statement:
--   Strict passage is right-continuous in its level, the payoff is right-continuous, and the discount supplies an integrable common dominating function.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_6f.hex_b4.Thm_Noba2021_Bridges_strictPassageRightLevelContinuous
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.drawdownPotentialRightContinuous {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (θ C : ℝ) (hθ : 0 < θ) (f : ℝ → ℝ) (hf : Measurable f)
    (hF : ∀ x, 0 ≤ f x ∧ f x ≤ C) (hRight : ∀ x, ContinuousWithinAt f (Ici x) x) :
    ∀ a ≥ 0, ContinuousWithinAt (fun b => Hres M θ b f b) (Ioi a) a := by sorry
