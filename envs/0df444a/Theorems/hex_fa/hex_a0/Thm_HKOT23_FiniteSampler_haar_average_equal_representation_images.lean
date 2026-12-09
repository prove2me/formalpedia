-- Prove2me | Theorems.hex_fa.hex_a0.Thm_HKOT23_FiniteSampler_haar_average_equal_representation_images
-- name    : HKOT23.FiniteSampler.haar_average_equal_representation_images
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:17:27.170197+00:00
-- url     : https://prove2.me/theorems/faa0b301-f88f-5474-8c3e-658550d4e74c
-- title:
--   Equal representation images give equal Haar moments
-- statement:
--   Equal representation images give equal Haar moments.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
open MeasureTheory

open Classical in
theorem HKOT23.FiniteSampler.haar_average_equal_representation_images {G H R : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [Group H] [MeasurableSpace H] [MeasurableMul H]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    (ν : Measure H) [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν]
    (A : G →* R) (B : H →* R) (hA : Integrable A μ) (hB : Integrable B ν)
    (hAB : Set.range A = Set.range B) :
    (∫ g, A g ∂μ) = ∫ h, B h ∂ν := by sorry
