-- Prove2me | Theorems.hex_fc.hex_6d.Thm_RefractedLevy2010_Bridges_bvDriftLaplaceDeficit
-- name    : RefractedLevy2010.Bridges.bvDriftLaplaceDeficit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:59:37.860856+00:00
-- url     : https://prove2.me/theorems/fc6dd519-68a9-5759-b1e3-bbb4378ccbcb
-- title:
--   Vanishing Laplace deficit for small-time slopes of bounded-variation losses
-- statement:
--   The stationary loss increment Laplace transform is determined by the normalized deficit of the Lévy exponent below its raw drift, which tends to zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.bvDriftLaplaceDeficit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation) :
    let S : ℝ → Ω → ℝ := fun t ω => (t.toNNReal : ℝ)*X.drift - X.X t.toNNReal ω
    ∀ t : ℝ, 0 < t →
      Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal
        (1 - Real.exp (-((n : ℝ)+1) * (S (t+1/((n : ℝ)+1)) ω-S t ω))) ∂P)
        atTop (𝓝 0)  := by sorry
