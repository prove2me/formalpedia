-- Prove2me | Theorems.hex_e0.hex_b0.Thm_RefractedLevy2010_Bridges_refractedRestartRestrictedLaw
-- name    : RefractedLevy2010.Bridges.refractedRestartRestrictedLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:45:19.570093+00:00
-- url     : https://prove2.me/theorems/e0b02e3e-d40c-5496-bba2-f6204bf26737
-- title:
--   Restarted refracted paths agree under the restricted law
-- statement:
--   Use the pathwise restart equation and uniqueness at the stopped state.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.refractedRestartRestrictedLaw {Ω Θ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (Q : Measure Ω) (hQ : Q ≪ P)
    (τ : Ω → ℝ≥0) (J : Ω → Θ) (hJ : Measurable J)
    (Z : ℝ≥0 → Θ → ℝ) (hZ : ∀ ω t, Z t (J ω) = X.X (τ ω+t) ω-X.X (τ ω) ω)
    (V : ℝ → ℝ≥0 → Θ → ℝ) (hV : Measurable (fun p : ℝ × ℝ≥0 × Θ => V p.1 p.2.1 p.2.2))
    (hEq : ∀ᵐ η ∂(Q.map J), ∀ (y : ℝ) (t : ℝ≥0),
      V y t η = y+Z t η -
        δ*(∫ s in (0 : ℝ)..(t : ℝ), if b < V y s.toNNReal η then (1 : ℝ) else 0)) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, U (τ ω+t) ω = V (U (τ ω) ω) t (J ω)  := by sorry
