-- Prove2me | Theorems.hex_f2.hex_cb.Thm_AvramDividend_Classical_avram_gbB216_original_selected_clipped_L2_all_horizons
-- name    : AvramDividend.Classical.avram_gbB216_original_selected_clipped_L2_all_horizons
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-13T07:18:25.993985+00:00
-- url     : https://prove2.me/theorems/f2cb9589-cee3-4669-8c5d-1cfdcf903301
-- title:
--   Original zero-jump controlled postpayment coefficients admit selected-band L2 mesh convergence across countable stopping horizons
-- statement:
--   For the original zero-jump Lévy source and original dividend process, measurable stopping clocks and a reward derivative continuous on an enclosing band, there exist freely chosen lower and upper clipping levels for which all countably indexed physical-time finite-mesh coefficients converge in integrated expected squared difference to their stopped limits.
-- source:
--   Gaussian B original selected-cutoff alternative to fixed prescribed boundary B100, using B207 and B215 to eliminate explicit measurability and amplitude assumptions.

import Mathlib
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_gbB216_original_selected_clipped_L2_all_horizons
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hν : X.ν = 0)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    (ρ : ℕ → Ω → ℝ≥0) (hρ : ∀ k, Measurable (ρ k))
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ)
    (alo ahi blo bhi : ℝ) (ha : alo < ahi)
    (hSep : ahi < blo) (hb : blo < bhi)
    (hDeriv : ∀ y ∈ Ioo alo bhi, ContinuousAt (deriv w) y) :
    let Y : ℝ≥0 → Ω → ℝ := fun s ω =>
      x + X.X s ω - rightLimit D s ω
    let K : ℝ → ℝ → ℕ → ℕ → ℝ → Ω → ℝ := fun a b k m t ω =>
      let Δ : ℝ≥0 := ((n k : ℕ) : ℝ≥0) /
        ((m + 1 : ℕ) : ℝ≥0)
      (Finset.range (m + 1)).sum (fun i =>
        let s : ℝ≥0 := (i : ℝ≥0) * Δ
        if (s : ℝ) ≤ t ∧ t < ((s + Δ : ℝ≥0) : ℝ) then
          if (s : ℝ) < (ρ k ω : ℝ) then
            Real.exp (-(q * (s : ℝ))) *
              (if Y (Real.toNNReal (s : ℝ)) ω ∈ Icc a b
                then deriv w (Y (Real.toNNReal (s : ℝ)) ω)
                else 1)
          else 0
        else 0)
    let H : ℝ → ℝ → ℕ → ℝ → Ω → ℝ := fun a b k t ω =>
      if t < (ρ k ω : ℝ) then
        Real.exp (-(q * t)) *
          (if Y (Real.toNNReal t) ω ∈ Icc a b
            then deriv w (Y (Real.toNNReal t) ω)
            else 1)
      else 0
    ∃ a ∈ Ioo alo ahi, ∃ b ∈ Ioo blo bhi,
      ∀ k : ℕ,
        Tendsto (fun m : ℕ =>
          ∫ t in Ioo (0 : ℝ) ((n k : ℕ) : ℝ),
            (∫ ω, (K a b k m t ω - H a b k t ω)^2 ∂P)
            ∂volume) atTop (𝓝 (0 : ℝ)) := by sorry
