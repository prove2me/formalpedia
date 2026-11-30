-- Prove2me | Theorems.hex_fe.hex_fe.Thm_AvramDividend_Classical_avram_p4_s3_original_predictable_negative_grid_sum_mean_zero_auto
-- name    : AvramDividend.Classical.avram_p4_s3_original_predictable_negative_grid_sum_mean_zero_auto
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-05T10:09:21.467806+00:00
-- url     : https://prove2.me/theorems/fefe5cae-8dc3-4b95-b2c0-ab787d46780e
-- title:
--   Original predictable negative-band finite-grid compensated martingale sums have integrable mean zero from automatic physical rates and full-band L²
-- statement:
--   For bounded deterministic time grids, measurable negative Borel bands within one physical cutoff and adapted L² weights, the actual compensated Lévy jump-count finite sum is integrable and has expectation exactly zero. Original-process source results discharge every conditional rectangle, count-measurability, finite Lévy-mass and L² premise; no independent physical pair axiom or law replacement appears.
-- source:
--   Original rate ea8700f6, original mark measurability 21acd1ce, ν-finiteness 86086cb2, new P4-S3 Borel-cell centred L², and accepted P4-G finite-grid zero-mean theorem 2b55625c.

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_p4_s3_original_predictable_negative_grid_sum_mean_zero_auto
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (cut : ℕ)
    (grid : ℕ → ℝ≥0) (hGrid : ∀ i, grid i ≤ grid (i + 1))
    (hBound : ∀ i, grid i ≤ T)
    (ε : ℝ) (hε : 0 < ε) (C : ℕ → Set ℝ)
    (hC : ∀ i, MeasurableSet (C i))
    (hBand : ∀ i, C i ⊆ Ioo (-1 : ℝ) (-ε))
    (hCut : ∀ i, C i ⊆ Iic (-(1 / ((cut : ℝ) + 1))))
    (N : ℕ → Ω → ℝ≥0∞)
    (hActual : ∀ i, N i = fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc (grid i) (grid (i + 1)) ×ˢ C i))
    (H : ℕ → Ω → ℝ)
    (hH : ∀ i, StronglyMeasurable[𝓕 (grid i)] (H i))
    (hHL2 : ∀ i, MemLp (H i) 2 P)
    (n : ℕ) :
    Integrable (fun ω =>
      ∑ i ∈ Finset.range n, H i ω *
        ((N i ω).toReal -
          (((grid (i + 1) - grid i : ℝ≥0) : ℝ≥0∞) *
            X.ν (C i)).toReal)) P ∧
    (∫ ω, (∑ i ∈ Finset.range n, H i ω *
      ((N i ω).toReal -
        (((grid (i + 1) - grid i : ℝ≥0) : ℝ≥0∞) *
          X.ν (C i)).toReal)) ∂P) = 0 := by sorry
