-- Prove2me | Theorems.hex_dd.hex_d3.Thm_AvramDividend_Classical_avram_pj_workerC_original_true_uniform_physical_stopped_discounted_negative_mark_diagonal_L2_energy
-- name    : AvramDividend.Classical.avram_pj_workerC_original_true_uniform_physical_stopped_discounted_negative_mark_diagonal_L2_energy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-19T12:59:50.348954+00:00
-- url     : https://prove2.me/theorems/ddd39364-e12e-448c-8c41-695c4b33a857
-- title:
--   Actual stopped original negative-mark compensated physical grid martingale has exact finite L2 squared-energy budget
-- statement:
--   For original negative Lévy jumps and post-right dividends under the true stopped clock, specialise the established L2 diagonal compensation equality for each uniform physical horizon grid, with original compensated count and clipped discounted pre-jump derivative.
-- source:
--   Proved e5423bde exact original fullcutoff stopped L2 diagonal equality.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_e5.hex_42.Thm_AvramDividend_Classical_avram_jump6_B_original_discounted_clipped_prejump_stopped_fullcutoff_diagonal_energy
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_pj_workerC_original_true_uniform_physical_stopped_discounted_negative_mark_diagonal_L2_energy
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
    Integrable (fun ω => ∑ i ∈ Finset.range m, (Z i ω)^2) P ∧
      (∫ ω, ∑ i ∈ Finset.range m, (Z i ω)^2 ∂P) =
        ∑ i ∈ Finset.range m,
          r i * ∫ ω, (if (ρ ω : WithTop ℝ≥0) ≤
            (grid i : WithTop ℝ≥0) then (0 : ℝ)
            else H i ω)^2 ∂P := by sorry
