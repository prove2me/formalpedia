-- Prove2me | Theorems.hex_e5.hex_52.Thm_Renaud2019_Parisian_Bridges_poissonClockOfRawPoints
-- name    : Renaud2019.Parisian.Bridges.poissonClockOfRawPoints
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:03.550475+00:00
-- url     : https://prove2.me/theorems/e5529482-4dfe-5f0c-82f3-e272d57efcf4
-- title:
--   Recover the Poisson clock by ordering active points
-- statement:
--   Almost sure local finiteness and unboundedness allow ordering the distinct occupied times. The ordered and unordered no-hit events agree.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_22.hex_d2.Thm_Renaud2019_Parisian_Bridges_orderedLocallyFiniteTimes
import Theorems.hex_3f.hex_9d.Thm_Renaud2019_Parisian_Bridges_orderedTimesMeasurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

theorem Renaud2019.Parisian.Bridges.poissonClockOfRawPoints {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (p : ℝ) (X : ℕ → Ξ → ℝ≥0) (A : ℕ → Set Ξ) (G : Set Ξ)
    (hX : ∀ i, Measurable (X i)) (hA : ∀ i, MeasurableSet (A i))
    (hG : MeasurableSet G) (hae : ∀ᵐ η ∂Q, η ∈ G)
    (hgood : ∀ η ∈ G, let S := {s | ∃ i, η ∈ A i ∧ X i η = s}
      S ⊆ Ioi 0 ∧ (∀ t, (S ∩ Iic t).Finite) ∧ ∀ t, ∃ s ∈ S, t < s)
    (hvoid : ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioi 0 → volume B < ⊤ →
      Q {η | ∀ i, η ∈ A i → (X i η : ℝ) ∉ B} =
        ENNReal.ofReal (Real.exp (-p*(volume B).toReal))) :
    ∃ (R : Measure (ℕ → ℝ≥0)) (T : ℕ → (ℕ → ℝ≥0) → ℝ≥0),
      IsPoissonClock R p T := by sorry
