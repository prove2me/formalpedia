-- Prove2me | Theorems.hex_f0.hex_8a.Thm_AvramDividend_Classical_avram_pj_original_fullnegative_stopped_clipped_physical_grid_martingale_uniform_L2_no_extra_hypotheses
-- name    : AvramDividend.Classical.avram_pj_original_fullnegative_stopped_clipped_physical_grid_martingale_uniform_L2_no_extra_hypotheses
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-20T12:52:40.373418+00:00
-- url     : https://prove2.me/theorems/f08abbfe-afb4-49d7-ad5d-21f89b3d1610
-- title:
--   True original stopped clipped negative Lévy-mark physical-grid full martingale sum has uniform L2 bound with automatic adaptedness, integrability and pairwise orthogonality
-- statement:
--   For the genuine original spectrally negative Lévy process and a true stopped, clipped, predictable discounted prepayment reserve derivative, the entire actual compensated full negative-cutoff physical-grid martingale sum has squared expectation at most K squared times n times the actual finite negative mark intensity. All count L1, cell L2, pairwise cross-product L1 and earlier-past predictability obligations follow automatically from the Proved original marked count measurability, genuine stopping event, discounted derivative predictability and original exact conditional isometry. No auxiliary measurability or moment hypotheses remain.

import Mathlib
import Theorems.hex_b5.hex_8e.Thm_AvramDividend_Classical_avram_pj_workerC_original_clipped_stopped_negative_mark_grid_L2_energy_unconditional
import Theorems.hex_c2.hex_96.Thm_AvramDividend_Classical_avram_pj_original_fullnegative_cutoff_adapted_physical_grid_exact_fullsum_L2
import Theorems.hex_61.hex_2d.Thm_AvramDividend_Classical_avram_pj_workerC_original_each_stopped_clipped_physical_marked_cell_MemLp2
import Theorems.hex_35.hex_32.Thm_AvramDividend_Classical_avram_pj_original_marked_grid_L2_each_cell_implies_all_cross_products_integrable
import Theorems.hex_d6.hex_07.Thm_AvramDividend_Classical_avram_pj_original_complete_negative_mark_cutoff_future_count_integrable
import Theorems.hex_c8.hex_59.Thm_AvramDividend_Classical_avram_pj_original_future_fullnegative_mark_grid_stopclipped_cross_weight_stronglyMeasurable
import Theorems.hex_94.hex_ee.Thm_AvramDividend_Classical_avram_wave3_04_postPaymentReserve_leftLim_stronglyPredictable
import Theorems.hex_fc.hex_dc.Thm_AvramDividend_Classical_avram_wave3_04_discounted_deriv_stronglyPredictable
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_pj_original_fullnegative_stopped_clipped_physical_grid_martingale_uniform_L2_no_extra_hypotheses
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (q K : ℝ) (hK : 0 ≤ K)
    (cut : ℕ) (ρ : Ω → ℝ≥0)
    (hρstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (ρ ω : WithTop ℝ≥0)))
    (n m : ℕ) (hn : 0 < n) :
    let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
    let grid : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
    let N : ℕ → Ω → ℝ≥0∞ := fun i ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc (grid i) (grid (i + 1)) ×ˢ Iic (-(1 / ((cut : ℝ) + 1))))
    let r : ℕ → ℝ := fun i =>
      (((grid (i + 1) - grid i : ℝ≥0) : ℝ≥0∞) *
        X.ν (Iic (-(1 / ((cut : ℝ) + 1))))).toReal
    let H : ℕ → Ω → ℝ := fun i ω =>
      max (-K) (min K (Real.exp (-(q * (grid i : ℝ))) *
        deriv w (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω)
          (grid i))))
    let Z : ℕ → Ω → ℝ := fun i ω =>
      (if (ρ ω : WithTop ℝ≥0) ≤ (grid i : WithTop ℝ≥0)
        then (0 : ℝ) else H i ω) * ((N i ω).toReal - r i)
    (∫ ω, (∑ i ∈ Finset.range m, Z i ω)^2 ∂P) ≤
      K^2 * ((n : ℝ) *
        (X.ν (Iic (-(1 / ((cut : ℝ) + 1))))).toReal) := by sorry
