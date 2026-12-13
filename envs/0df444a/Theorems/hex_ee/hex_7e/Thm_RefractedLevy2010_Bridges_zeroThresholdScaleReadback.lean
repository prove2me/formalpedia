-- Prove2me | Theorems.hex_ee.hex_7e.Thm_RefractedLevy2010_Bridges_zeroThresholdScaleReadback
-- name    : RefractedLevy2010.Bridges.zeroThresholdScaleReadback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:29.125281+00:00
-- url     : https://prove2.me/theorems/ee7ee245-147c-572c-a42d-2b3786e63dc5
-- title:
--   The zero-threshold scale identities read back to the drift-shifted process
-- statement:
--   The zero-threshold scale identities read back to the drift-shifted process.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.zeroThresholdScaleReadback {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q r x : ℝ) (hδ : Standing X δ) (hq : 0≤q) (hr : 0<r) (hx : 0<x)
    (hrψ : X.ψ r-q=δ*r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hWc : AbsolutelyContinuousOnInterval W 0 x) (hVc : AbsolutelyContinuousOnInterval V 0 x)
    (hConv : V x=W x+δ*(V 0*W x+(∫ z in (0:ℝ)..x,deriv V z*W (x-z)))) :
    let C := tailLaplace (deriv W) r 0
    z W V q δ 0 x=Z V q x ∧
    C=δ⁻¹-W 0 ∧ w W V δ 0 x 0=(1-δ*W 0)*V x ∧
    tailLaplace W r 0=(δ*r)⁻¹  := by sorry
