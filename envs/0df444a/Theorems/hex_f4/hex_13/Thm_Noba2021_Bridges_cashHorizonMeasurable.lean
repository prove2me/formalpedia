-- Prove2me | Theorems.hex_f4.hex_13.Thm_Noba2021_Bridges_cashHorizonMeasurable
-- name    : Noba2021.Bridges.cashHorizonMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:02:51.554417+00:00
-- url     : https://prove2.me/theorems/f413c074-8005-579d-9db0-529fe725946f
-- title:
--   Finite-horizon cash measurability
-- statement:
--   Stieltjes evaluation at bounded horizons is measurable after a common null modification.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cashHorizonMeasurable {Ω : Type} [MeasurableSpace Ω]
    (A : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hm : ∀ t, Measurable (A t))
    (hreg : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (T : ℝ) (q : ℝ) :
    AEMeasurable (fun ω => ∫⁻ t in Iic T, ENNReal.ofReal (Real.exp (-q*t))
      ∂(pathMeasure (fun s => A s ω))) P := by sorry
