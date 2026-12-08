-- Prove2me | Theorems.hex_f5.hex_71.Thm_LoeffenRenaud2010_Bridges_actual_avram_deficit_integrable_envelope
-- name    : LoeffenRenaud2010.Bridges.actual_avram_deficit_integrable_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:50:34.422483+00:00
-- url     : https://prove2.me/theorems/f57150e7-cedd-591f-bddb-3e5e240d060f
-- title:
--   An integrable envelope for original-law discounted deficits
-- statement:
--   Use the jump sum discounted at half the interest rate and retain the other half of the ruin-time discount.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_deficit_integrable_envelope {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (hq : 0 < q)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    ∃ E : Ω → ℝ, Integrable E P ∧ ∀ᵐ w ∂P, 0 ≤ E w ∧
      ∀ (x : ℝ) (D : ℝ≥0 → Ω → ℝ),
      LoeffenRenaud2010.admissible X x D →
      (ruinTime X x D w ≠ ⊤ → LoeffenRenaud2010.terminalSurplus X x D w ≤ 0) →
      (ruinTime X x D w = 0 → LoeffenRenaud2010.terminalSurplus X x D w = 0) →
      ‖LoeffenRenaud2010.discountedTerminal X q x 0 1 D w‖ ≤
        (if ruinTime X x D w = ⊤ then 0 else
          Real.exp (-(q/2) * (ruinTime X x D w).toReal)) * E w ∧
      ‖LoeffenRenaud2010.discountedTerminal X q x 0 1 D w‖ ≤ E w := by
  sorry
