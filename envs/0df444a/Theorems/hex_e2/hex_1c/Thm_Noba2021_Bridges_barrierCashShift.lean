-- Prove2me | Theorems.hex_e2.hex_1c.Thm_Noba2021_Bridges_barrierCashShift
-- name    : Noba2021.Bridges.barrierCashShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:15:05.627954+00:00
-- url     : https://prove2.me/theorems/e21cbf40-c6ca-586a-8997-ab95f12344f6
-- title:
--   Exact initial cash shift for barrier values
-- statement:
--   Shifting an exterior reserve to the boundary adds exactly one initial dividend or injection to the two discounted cash flows.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_bb.hex_f8.Thm_Noba2021_Bridges_shiftedBarrierPolicy
import Theorems.hex_4d.hex_2c.Thm_Noba2021_Bridges_initialAtomDiscountShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.barrierCashShift {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x z l r q : ℝ) (ha : Eligible M a)
    (hz : z ∈ Icc 0 a) (hl : 0 ≤ l) (hr : 0 ≤ r) (hx : x-z=l-r)
    (hU : 0 < l → z=a) (hD : 0 < r → z=0) (h0 : l=0 ∨ r=0) :
    dividendNPV P q (barrier M a x) = dividendNPV P q (barrier M a z) + ENNReal.ofReal l ∧
      injectionNPV P q (barrier M a x) = injectionNPV P q (barrier M a z) + ENNReal.ofReal r := by sorry
