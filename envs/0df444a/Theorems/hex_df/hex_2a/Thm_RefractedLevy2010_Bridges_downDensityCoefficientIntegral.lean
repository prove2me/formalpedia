-- Prove2me | Theorems.hex_df.hex_2a.Thm_RefractedLevy2010_Bridges_downDensityCoefficientIntegral
-- name    : RefractedLevy2010.Bridges.downDensityCoefficientIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:44:41.691581+00:00
-- url     : https://prove2.me/theorems/df2ab82b-fbc7-54b2-9f05-64a43bdb42e5
-- title:
--   Exact integral of the one-sided density coefficient
-- statement:
--   Split at the refraction threshold and integrate the derivative tail in the observation level. The boundary contribution cancels the exponential branch.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem RefractedLevy2010.Bridges.downDensityCoefficientIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (δ q r b : ℝ) (hδ : 0 < δ) (hq : 0 ≤ q) (hr : 0 < r) (hb : 0 ≤ b)
    (hrψ : X.ψ r-q = δ*r)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hD0 : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0)) :
    let c (y : ℝ) := if b ≤ y then Real.exp (-r*y)/δ else
      tailLaplace (fun z => deriv W (z-y)) r b
    IntegrableOn c (Ici 0) ∧ (∫ y in Ici (0 : ℝ),c y) = tailLaplace W r b  := by sorry
