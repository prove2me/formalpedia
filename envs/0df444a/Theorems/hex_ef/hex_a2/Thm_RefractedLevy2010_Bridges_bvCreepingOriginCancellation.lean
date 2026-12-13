-- Prove2me | Theorems.hex_ef.hex_a2.Thm_RefractedLevy2010_Bridges_bvCreepingOriginCancellation
-- name    : RefractedLevy2010.Bridges.bvCreepingOriginCancellation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:07:43.470025+00:00
-- url     : https://prove2.me/theorems/efa272b8-0e65-5f16-94be-c5286e9b8e93
-- title:
--   Exact zero-reserve cancellation in bounded variation
-- statement:
--   Exact zero-reserve cancellation in bounded variation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem RefractedLevy2010.Bridges.bvCreepingOriginCancellation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q r B : ℝ) (hδ : Standing X δ) (hb : 0≤b) (hq : 0<q) (hr : 0<r)
    (hBV : X.BoundedVariation) (hψ : X.ψ r-q=δ*r) (hRay : ∀ θ>B,q<X.ψ θ)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hDen : tailLaplace (deriv W) r b≠0)
    (hDn : ∀ᵐ y ∂(volume : Measure ℝ),0≤downDensity W V δ b r 0 y)
    (hLip : ∀ a b,0<a → a≤b → ∃ K : ℝ≥0,LipschitzOnWith K W (Icc a b))
    (hAC : ∀ s t : ℝ, 0 ≤ s → s ≤ t → AbsolutelyContinuousOnInterval W s t) :
    z W V q δ b 0 - q*tailLaplace W r b/tailLaplace (deriv W) r b*w W V δ b 0 0 -
      (∫⁻ y,ENNReal.ofReal (downDensity W V δ b r 0 y)*X.ν (Iio 0 ∩ {z | y+z<0})).toReal=0  := by sorry
