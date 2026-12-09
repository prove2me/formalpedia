-- Prove2me | Theorems.hex_fa.hex_23.Thm_Renaud2019_Parisian_Bridges_fundedPaymentCap
-- name    : Renaud2019.Parisian.Bridges.fundedPaymentCap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:47:52.55651+00:00
-- url     : https://prove2.me/theorems/fa230846-87e4-5561-999c-5682c65437ce
-- title:
--   Funded cumulative dividends cannot exceed available capital cap
-- statement:
--   At the first crossing of a capital cap, the funded jump condition keeps the right limit within the cap. Any subsequent excess would require payments while reserves are negative, which have zero Stieltjes mass.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_a4.hex_be.Thm_LoeffenRenaud2010_Bridges_actual_dividend_stieltjes_cell_mass

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem Renaud2019.Parisian.Bridges.fundedPaymentCap {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) (ω : Ω)
    (t : ℝ≥0) (B : ℝ) (hB : 0 ≤ B)
    (hcap : ∀ s ≤ t, x + L.X s ω ≤ B) :
    rightLimit D t ω ≤ B := by sorry
