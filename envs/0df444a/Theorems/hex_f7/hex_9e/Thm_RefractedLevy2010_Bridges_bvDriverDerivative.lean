-- Prove2me | Theorems.hex_f7.hex_9e.Thm_RefractedLevy2010_Bridges_bvDriverDerivative
-- name    : RefractedLevy2010.Bridges.bvDriverDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:00:51.039021+00:00
-- url     : https://prove2.me/theorems/f79ea1f3-87ac-5743-a799-b27ff0793af0
-- title:
--   The actual bounded-variation Lévy driver has its raw drift as time derivative a.e.
-- statement:
--   The stationary loss has monotone paths and vanishing Laplace slope deficit; hence almost all of its paths have zero derivative at Lebesgue almost every positive time.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.bvDriverDerivative {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasDerivAt (fun t => X.X t.toNNReal ω) X.drift t  := by sorry
