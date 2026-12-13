-- Prove2me | Theorems.hex_db.hex_b9.Thm_RefractedLevy2010_Bridges_canonicalPathMarginals
-- name    : RefractedLevy2010.Bridges.canonicalPathMarginals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:06:43.304182+00:00
-- url     : https://prove2.me/theorems/dbb966ab-f854-548b-88d0-938a955b8599
-- title:
--   Small-universe canonical path law preserving every marginal and Lévy exponent
-- statement:
--   Use the range of complete driving paths and its natural filtration, and push the original probability measure forward along that path map.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open AvramDividend.Classical MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.canonicalPathMarginals {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ (S : Type) (mS : MeasurableSpace S) (Q : @Measure S mS)
      (𝓖 : Filtration ℝ≥0 mS) (Y : SpectrallyNegativeLevy Q 𝓖),
      Y.ψ = X.ψ ∧ ∀ t, Q.map (Y.X t) = P.map (X.X t)  := by sorry
