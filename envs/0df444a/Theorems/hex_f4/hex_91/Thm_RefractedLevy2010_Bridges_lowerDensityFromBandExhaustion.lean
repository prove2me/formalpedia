-- Prove2me | Theorems.hex_f4.hex_91.Thm_RefractedLevy2010_Bridges_lowerDensityFromBandExhaustion
-- name    : RefractedLevy2010.Bridges.lowerDensityFromBandExhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:14:42.791957+00:00
-- url     : https://prove2.me/theorems/f49195d3-0983-5747-887e-7e8113b0a5ff
-- title:
--   Lower-killed refracted resolvent from the exact finite band density
-- statement:
--   Exhaust the upper boundary, use the precise scale-kernel limits, and identify the limiting density on all Borel sets.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem RefractedLevy2010.Bridges.lowerDensityFromBandExhaustion {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x q : ℝ) (hδ : Standing X δ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p) (hr : IsRoot (fun θ => X.ψ θ-δ*θ) q r)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (hBand : ∀ a : ℝ, 0 < a → x ≤ a → b ≤ a →
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω)) (bandDensity W V δ b a x)) :
    HasDensity P U q (lower U 0) (downDensity W V δ b r x)  := by sorry
