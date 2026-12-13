-- Prove2me | Theorems.hex_e5.hex_77.Thm_RefractedLevy2010_Bridges_refractionExistenceGaussian
-- name    : RefractedLevy2010.Bridges.refractionExistenceGaussian
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:00:13.831172+00:00
-- url     : https://prove2.me/theorems/e5776a19-31f6-57c1-86e3-0f3d091e7983
-- title:
--   Strong refracted solution with a nonzero Gaussian coefficient
-- statement:
--   Construct an adapted jointly measurable, cadlag solution with the actual driver when its Gaussian coefficient is positive. Retain the exact equation simultaneously at all nonnegative times. This is the existence half only; pathwise uniqueness is already proved.
-- source:
--   Kyprianou and Loeffen (2010), Theorem 1, Remark 2, and Sections 3 and 6.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.Bridges.refractionExistenceGaussian
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hgaussian : 0 < X.σ)
    (b x : ℝ) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U := by sorry
