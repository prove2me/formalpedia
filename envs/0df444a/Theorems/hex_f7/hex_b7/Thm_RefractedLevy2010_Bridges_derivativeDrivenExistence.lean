-- Prove2me | Theorems.hex_f7.hex_b7.Thm_RefractedLevy2010_Bridges_derivativeDrivenExistence
-- name    : RefractedLevy2010.Bridges.derivativeDrivenExistence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:59:37.083397+00:00
-- url     : https://prove2.me/theorems/f7b7aea2-9930-529d-944d-405b55de7681
-- title:
--   Strong refracted solution when the driver has a.e. derivative exceeding the payout rate
-- statement:
--   Construct jointly measurable Picard solutions to ordered ramp feedback; on a full-measure set their monotone limit solves the hard equation. Completeness patches exceptional paths, and the original-driver argument gives adaptedness.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.derivativeDrivenExistence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b x d : ℝ) (hδ : 0 ≤ δ) (hd : δ < d)
    (hD : ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasDerivAt (fun t => X.X t.toNNReal ω) d t) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U  := by sorry
