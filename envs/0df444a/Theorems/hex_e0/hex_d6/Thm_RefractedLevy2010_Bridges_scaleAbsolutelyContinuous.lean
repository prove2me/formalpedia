-- Prove2me | Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
-- name    : RefractedLevy2010.Bridges.scaleAbsolutelyContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:30:08.07722+00:00
-- url     : https://prove2.me/theorems/e0d62c38-3c2e-5716-b8a8-e698cb58c1cd
-- title:
--   The scale function is absolutely continuous on nonnegative compact intervals
-- statement:
--   Its locally integrable derivative recovers every increment including zero, so the scale agrees with an absolutely continuous primitive.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.scaleAbsolutelyContinuous {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : AbsolutelyContinuousOnInterval W a b  := by sorry
