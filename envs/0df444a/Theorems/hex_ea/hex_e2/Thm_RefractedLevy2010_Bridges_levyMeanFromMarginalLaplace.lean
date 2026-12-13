-- Prove2me | Theorems.hex_ea.hex_e2.Thm_RefractedLevy2010_Bridges_levyMeanFromMarginalLaplace
-- name    : RefractedLevy2010.Bridges.levyMeanFromMarginalLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:52:20.90132+00:00
-- url     : https://prove2.me/theorems/eae2def1-9ebf-5187-b97b-8126e9fa468a
-- title:
--   The right Laplace exponent derivative at zero is the integrable driver mean
-- statement:
--   Dominate positive and negative parts of the exponential difference quotient and apply dominated convergence at zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 700000

theorem RefractedLevy2010.Bridges.levyMeanFromMarginalLaplace {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hm : Integrable (X.X 1) P) :
    HasDerivWithinAt X.ψ (∫ ω, X.X 1 ω ∂P) (Ici 0) 0  := by sorry
