-- Prove2me | Theorems.hex_fd.hex_c7.Thm_AvramDividend_Classical_avram_pj_workerC_actual_clipped_cell_caplinear_full_dividend_nonpos_v2
-- name    : AvramDividend.Classical.avram_pj_workerC_actual_clipped_cell_caplinear_full_dividend_nonpos_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-19T20:51:15.078336+00:00
-- url     : https://prove2.me/theorems/fdc74c36-87d4-4764-b6db-b31cd30c6cf8
-- title:
--   Original true clipped grid full dividend loss nonpositive for caplinear value without pre-reserve cap
-- statement:
--   At original ruin-clipped physical grid endpoints, full within-cell rightLimit D dividend variation is nonpositive relative to lost globally caplinear value V, even when prepayment reserve exceeds finite cap. The postreserve nonnegative and monotone strategy assumptions are explicitly required; the genuine compensated-jump source remains separate.
-- source:
--   Proved global caplinear finite-cell signed source 5acde692, which itself uses proved a4675c8a; replaces the overly restrictive pre-reserve cap assumption of proved b26a0c39. Corrects the V(post) vs w(post) mismatch in the prior published draft, which has no guarantee of post<=cap.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_5a.hex_cd.Thm_AvramDividend_Classical_avram_pj_workerC_caplinear_allcell_discounted_cash_loss_nonpos
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_pj_workerC_actual_clipped_cell_caplinear_full_dividend_nonpos_v2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x q : ℝ) (C : ℝ≥0∞) (hC : 0 < C) (w V : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_smooth : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      1 ≤ deriv w y)
    (hVtop : C = ⊤ → ∀ z : ℝ, V z = w z)
    (hVfinite : C ≠ ⊤ → ∀ z : ℝ,
      V z = if z ≤ C.toReal then w z
        else w C.toReal + (z - C.toReal))
    (D : ℝ≥0 → Ω → ℝ)
    (n m : ℕ) (ρ : Ω → ℝ≥0) (ω : Ω)
    (u : ℕ → ℝ≥0)
    (hu : ∀ i, u i = min
      ((i : ℝ≥0) * ((n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0))) (ρ ω))
    (hDmono : ∀ i ∈ Finset.range (m + 1),
      rightLimit D (u i) ω ≤ rightLimit D (u (i + 1)) ω)
    (hpost : ∀ i ∈ Finset.range (m + 1),
      0 ≤ x + X.X (u (i + 1)) ω - rightLimit D (u (i + 1)) ω) :
    (∑ i ∈ Finset.range (m + 1),
      Real.exp (-(q * (u (i + 1) : ℝ))) *
        ((rightLimit D (u (i + 1)) ω - rightLimit D (u i) ω) -
          (V (x + X.X (u (i + 1)) ω - rightLimit D (u i) ω) -
           V (x + X.X (u (i + 1)) ω -
              rightLimit D (u (i + 1)) ω)))) ≤ 0 := by sorry
