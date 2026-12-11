-- Prove2me | Theorems.hex_db.hex_93.Thm_Mata2024_Bridges_measurableCountablePolicyCash
-- name    : Mata2024.Bridges.measurableCountablePolicyCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.498472+00:00
-- url     : https://prove2.me/theorems/db9397fd-e7c6-556e-8556-b64cfa00adf7
-- title:
--   Measurable Countable Policy Cash
-- statement:
--   Measurable Countable Policy Cash. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.measurableCountablePolicyCash {Ω E C : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace C] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (j : E) (z : ℕ→ℝ) (ρ : ℕ→Policy Ω) (hρ : ∀ n,switchAdmissible S j (z n) (ρ n))
    (y : C→ℝ) (hmY : Measurable y) (k : C→ℕ) (hmK : Measurable k)
    (hK : ∀ c, y c ≤ z (k c)) :
    let τ (c : C) : Policy Ω := ⟨(ρ (k c)).L,fun t ω => (ρ (k c)).R t ω+(z (k c)-y c)⟩
    (∀ c, switchAdmissible S j (y c) (τ c)) ∧
    (∀ c, switchNPV S j (τ c).R = switchNPV S j (ρ (k c)).R+ENNReal.ofReal (z (k c)-y c)) ∧
    Measurable (fun c => switchNPV S j (τ c).L) ∧ Measurable (fun c => switchNPV S j (τ c).R) := by sorry
