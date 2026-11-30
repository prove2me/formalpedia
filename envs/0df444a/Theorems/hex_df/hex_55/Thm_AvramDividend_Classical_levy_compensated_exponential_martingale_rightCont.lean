-- Prove2me | Theorems.hex_df.hex_55.Thm_AvramDividend_Classical_levy_compensated_exponential_martingale_rightCont
-- name    : AvramDividend.Classical.levy_compensated_exponential_martingale_rightCont
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:42:53.542447+00:00
-- url     : https://prove2.me/theorems/df55b3bc-b5b3-5b20-bff1-b7e3a12897be
-- title:
--   Compensated Lévy exponential is a martingale in the right-continuous filtration
-- statement:
--   Take deterministic stopping time s in the proved right-continuous-filtration conditional exponential increment theorem. The stopping-time sigma algebra is the right-continuous filtration at s by Mathlib's constant stopping-time identity. The compensated exponential at t factors into the adapted value at s times the compensated future increment, whose conditional expectation is one. The conditional expectation pull-out identity and known integrability establish the martingale property in the actual right-continuation of the Avram filtration.
-- source:
--   AvramDividend.Classical.avram_wave6_03_original_rightCont_stopped_compensated_exponential_unit_condExp (731576f3-00fb-496a-9d04-2fec81d6bfa6); AvramDividend.Classical.levy_compensated_exponential_martingale (b707e3a2-56a3-4a7b-af9e-53cba9e3731b).

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Martingale.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem AvramDividend.Classical.levy_compensated_exponential_martingale_rightCont
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (θ : ℝ) (hθ : 0 ≤ θ) :
    Martingale (fun t ω =>
      Real.exp (θ * X.X t ω - (t : ℝ) * X.ψ θ)) F.rightCont P := by sorry
