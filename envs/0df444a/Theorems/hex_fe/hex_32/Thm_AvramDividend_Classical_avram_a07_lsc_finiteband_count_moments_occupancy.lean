-- Prove2me | Theorems.hex_fe.hex_32.Thm_AvramDividend_Classical_avram_a07_lsc_finiteband_count_moments_occupancy
-- name    : AvramDividend.Classical.avram_a07_lsc_finiteband_count_moments_occupancy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:02:27.538703+00:00
-- url     : https://prove2.me/theorems/fe322ae7-ae3c-5b97-a0e8-bd23d6c825c2
-- title:
--   Finite-band intrinsic count realisation and quadratic occupancy bounds for all Lévy activity
-- statement:
--   A finite separated negative-mark count has a natural number realisation; its occupancy error and collision probability are bounded by the squared intensity of the enclosing full cutoff band. This is sufficient for the rare-cell Poisson limit, using only public full-band factorial moments.
-- source:
--   Intrinsic marked count Campbell mean, finite-band factorial moment and rare-cell count estimates.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Nat
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_finiteband_count_moments_occupancy
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ) (hB : MeasurableSet B)
    (j : ℕ) (hSep : B ⊆ Iic (-(1 / ((j : ℝ) + 1)))) (hν : X.ν B < ⊤) :
    let N : Ω → ℝ≥0∞ := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)
    let r : ℝ := ((T : ℝ≥0∞) * X.ν B).toReal
    let R : ℝ := ((T : ℝ≥0∞) * X.ν (Iic (-(1 / ((j : ℝ) + 1))))).toReal
    ∃ K : Ω → ℕ, Measurable K ∧
      (∀ᵐ ω ∂P, N ω = (K ω : ℝ≥0∞)) ∧
      (r - R ^ 2 ≤ 1 - (P {ω | N ω = 0}).toReal ∧
        1 - (P {ω | N ω = 0}).toReal ≤ r) ∧
      (P {ω | (2 : ℝ) ≤ (N ω).toReal}).toReal ≤ R ^ 2 / 2 := by sorry
