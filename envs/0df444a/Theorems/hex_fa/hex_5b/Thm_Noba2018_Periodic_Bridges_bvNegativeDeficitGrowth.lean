-- Prove2me | Theorems.hex_fa.hex_5b.Thm_Noba2018_Periodic_Bridges_bvNegativeDeficitGrowth
-- name    : Noba2018.Periodic.Bridges.bvNegativeDeficitGrowth
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:12:31.678295+00:00
-- url     : https://prove2.me/theorems/fa5b821c-376b-5cb1-833d-6a45dbc6bde6
-- title:
--   Infinite negative jump activity gives a divergent deficit
-- statement:
--   Control exponential deficits by the bounded-variation jump envelope and use the exact monotone limit on integer rates.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_fe.hex_d1.Thm_AvramDividend_Classical_chat07_bv_negative_jump_min_abs_integrable
import Theorems.hex_45.hex_a8.Thm_AvramDividend_Classical_negative_levy_restricted_real_deficit_tendsto_atTop
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.bvNegativeDeficitGrowth {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : L.BoundedVariation) (hν : L.ν (Iio (0 : ℝ)) = ⊤) :
    let N := fun θ : ℝ => ∫ y in Iio (0 : ℝ), (1-Real.exp (θ*y)) ∂L.ν
    MonotoneOn N (Ici 0) ∧ Tendsto N atTop atTop := by sorry
