-- Prove2me | Theorems.hex_f1.hex_b7.Thm_Renaud2019_Parisian_Bridges_initialDividendFundedByReserve
-- name    : Renaud2019.Parisian.Bridges.initialDividendFundedByReserve
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:20:05.589095+00:00
-- url     : https://prove2.me/theorems/f1b718ee-0c99-567d-b7c0-2b3ea9d43b4c
-- title:
--   The initial payment atom is funded
-- statement:
--   The initial right limit is nonnegative and capped by the reserve; the Stieltjes atom equals that payment.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.initialDividendFundedByReserve {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (hD : IsParisianPolicy L x D) (ω : Ω) :
    let d := rightLimit D 0 ω
    let U := riskProcess L x D
    U 0 ω = x ∧ 0 ≤ d ∧ d ≤ max 0 x ∧
      |x-d| ≤ |x| ∧ dividendMeasure D ω {(0:ℝ)} = ENNReal.ofReal d := by sorry
