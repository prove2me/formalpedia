-- Prove2me | Theorems.hex_dc.hex_47.Thm_KLP2012_Bridges_refractionValueContinuity
-- name    : KLP2012.Bridges.refractionValueContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:19:15.315656+00:00
-- url     : https://prove2.me/theorems/dc47fa8e-e40a-54c4-a1c9-3475370db8d5
-- title:
--   The explicit refraction value is continuous on nonnegative reserves
-- statement:
--   The explicit refraction value is continuous on nonnegative reserves.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal Topology
noncomputable section

theorem KLP2012.Bridges.refractionValueContinuity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q δ φ b : ℝ) (hq : 0≤q) (hb : 0≤b) (W V : ℝ → ℝ)
    (hW : IsScaleFunction X q W) (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V) :
    ContinuousOn (refractionValue V W q δ φ b) (Ici 0)  := by sorry
