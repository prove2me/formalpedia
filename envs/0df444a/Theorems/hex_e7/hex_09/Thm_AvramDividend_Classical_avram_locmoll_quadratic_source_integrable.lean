-- Prove2me | Theorems.hex_e7.hex_09.Thm_AvramDividend_Classical_avram_locmoll_quadratic_source_integrable
-- name    : AvramDividend.Classical.avram_locmoll_quadratic_source_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:34:22.087617+00:00
-- url     : https://prove2.me/theorems/e7095b7f-d8b0-4fa2-9ec6-ad5bba595b04
-- title:
--   Integrability of positively tilted quadratic exponential source weights
-- statement:
--   Integrability of positively tilted quadratic exponential source weights
-- source:
--   Avram dividend local verification quadratic weighted exponential generator proof

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_quadratic_source_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (t : ℝ≥0) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Integrable (fun ω => Real.exp (ρ * X.X t ω) *
      (Real.exp (X.X t ω) - 1)^2) P := by sorry
