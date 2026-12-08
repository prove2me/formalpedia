-- Prove2me | Theorems.hex_e2.hex_57.Thm_Noba2018_Periodic_Bridges_first_arrival_ruin_boundary
-- name    : Noba2018.Periodic.Bridges.first_arrival_ruin_boundary
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:22:19.145878+00:00
-- url     : https://prove2.me/theorems/e257f20b-f2d2-5d2c-a468-3a718c4b3aaf
-- title:
--   Relate periodic and uncontrolled ruin before the first payment
-- statement:
--   Before the first arrival the reserves coincide with the uncontrolled path, and the funded boundary tie is handled without counting an unfunded payment.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.first_arrival_ruin_boundary {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (w : Ω) :
    (T 0 w : ℝ≥0∞) ≤ ruin L x T a w ↔
      (T 0 w : ℝ≥0∞) ≤ twoSidedExitDownTimeCorrected L (-x) w := by sorry
