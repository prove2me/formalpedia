-- Prove2me | Theorems.hex_f2.hex_95.Thm_RefractedLevy2010_Bridges_integratedRefractedKernel
-- name    : RefractedLevy2010.Bridges.integratedRefractedKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:44:42.080507+00:00
-- url     : https://prove2.me/theorems/f2951f4d-4d71-5301-824c-075853017800
-- title:
--   Integrated refracted kernel on a finite band
-- statement:
--   Use the kernel split, Fubini down to the untranslated scale derivative, and the exact scale convolution identity.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem RefractedLevy2010.Bridges.integratedRefractedKernel {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V) :
    (∫ y in Icc 0 a,kernel W V δ b x y) =
      (∫ y in (0 : ℝ)..x,W y)+δ*(∫ y in b..x,V (x-y)*W y)  := by sorry
