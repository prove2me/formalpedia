-- Prove2me | Theorems.hex_e7.hex_48.Thm_RefractedLevy2010_Bridges_bvRefractionAboveThreshold
-- name    : RefractedLevy2010.Bridges.bvRefractionAboveThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:22:38.43114+00:00
-- url     : https://prove2.me/theorems/e74823e6-0f58-5961-bbc4-17c51edfc152
-- title:
--   A bounded-variation refracted path agrees with the shifted driver up to its lower threshold passage
-- statement:
--   The positive drift exceeds the debit rate, so threshold-level occupation vanishes. Before the first lower crossing the debit runs at its full rate.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.bvRefractionAboveThreshold {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), U t.toNNReal ω ≠ b) ∧
      (∀ t : ℝ≥0, x+X.X t ω-δ*(t : ℝ) ≤ U t ω) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ lower U b ω → U t ω = x+X.X t ω-δ*(t : ℝ)  := by sorry
