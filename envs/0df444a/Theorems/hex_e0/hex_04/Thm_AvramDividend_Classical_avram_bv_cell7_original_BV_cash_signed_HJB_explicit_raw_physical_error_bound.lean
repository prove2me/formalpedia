-- Prove2me | Theorems.hex_e0.hex_04.Thm_AvramDividend_Classical_avram_bv_cell7_original_BV_cash_signed_HJB_explicit_raw_physical_error_bound
-- name    : AvramDividend.Classical.avram_bv_cell7_original_BV_cash_signed_HJB_explicit_raw_physical_error_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-07T11:44:54.872785+00:00
-- url     : https://prove2.me/theorems/e004c924-45e9-4627-a437-ff996488c6ea
-- title:
--   Original BV stopped cash and terminal pathwise dominated by exact compensated source and explicit raw physical-grid error
-- statement:
--   For the true bounded-variation spectrally negative Levy process and admissible original dividends, the time-zero right payment, all stopped half-open cash cells and the surviving original pre-right-payment terminal satisfy an almost-sure pathwise upper bound by initial value plus the exact signed physical-cell compensated HJB source and an explicitly defined nonnegative positive-part raw-to-H grid discrepancy. The last ruin/horizon contact cash is included once in the discrepancy. The exact compensated source has an integrable nonpositive expected generator budget by the accepted original physical HJB theorem. The proof uses the separately Proved full original cash/contact bound and a finite real-order calculation; no assumption about the raw-to-H error is introduced. Its positive part still requires a genuine original uniform-grid L1 vanishing proof for canonical P3-GRID4.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_13.hex_59.Thm_AvramDividend_Classical_avram_p3_grid4_original_full_stopped_cash_plus_contact_error_budget
import Theorems.hex_b8.hex_6d.Thm_AvramDividend_Classical_avram_bv_cell7_original_BV_physical_HJB_signed_grid_expected_nonpositive

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_bv_cell7_original_BV_cash_signed_HJB_explicit_raw_physical_error_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (x : ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (w : ℝ → ℝ) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hwC1 : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ z : ℝ, 0 < z →
      ENNReal.ofReal z < C → 1 ≤ deriv w z)
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
        w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (q : ℝ) (hq : 0 ≤ q)
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (T : ℝ≥0) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 2)
    (hab : ∀ n, a n ≤ b n)
    (hBand : ∀ n, Icc (a n / 2) (b n) ⊆
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (n m : ℕ) :
    let τ : Ω → ℝ≥0 := fun ω =>
      (min (ruinTime X x D ω) (T : ℝ≥0∞)).toNNReal
    let E : Set (ℝ≥0 × Ω) := {p |
      (p.1 : ℝ≥0∞) ≤ (τ p.2 : ℝ≥0∞) ∧
      Function.leftLim
        (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1 ∈ Icc (a n) (b n)}
    let G : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      if p.1 ∈ E ∧ p.2 < 0 then
        Real.exp (-(q * (p.1.1 : ℝ))) *
          (w (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2) p.1.1 + p.2) -
           w (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2) p.1.1))
      else 0
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      if (p.1.1 : ℝ≥0∞) ≤ (τ p.1.2 : ℝ≥0∞) then G p else 0
    let F : (ℝ≥0 × Ω) → ℝ := fun p =>
      if p ∈ E then Real.exp (-(q * (p.1 : ℝ))) *
        (X.drift * deriv w (Function.leftLim
          (fun v : ℝ≥0 => x + X.X v p.2 - rightLimit D v p.2) p.1) +
         (∫ z in Iio (0 : ℝ),
            w (Function.leftLim
              (fun v : ℝ≥0 => x + X.X v p.2 - rightLimit D v p.2) p.1 + z) -
            w (Function.leftLim
              (fun v : ℝ≥0 => x + X.X v p.2 - rightLimit D v p.2) p.1) ∂X.ν) -
         q * w (Function.leftLim
          (fun v : ℝ≥0 => x + X.X v p.2 - rightLimit D v p.2) p.1))
      else 0
    let Comp : Ω → ℝ := fun ω =>
      ∫ t, ∫ z, H ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
        ∂(((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal)
    let B : Ω → ℝ := fun ω =>
      ∫ t, F (t, ω)
        ∂(((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal)
    ∃ J : Ω → ℝ,
      (∀ᵐ ω ∂P,
        (let u : ℕ → ℝ≥0 := fun i =>
          min (((min i (m + 1) : ℕ) : ℝ≥0) * (T / (m + 1))) (τ ω)
         let V : ℝ → ℝ := fun z =>
           if C = ⊤ then w z else if z ≤ C.toReal then w z
           else w C.toReal + (z - C.toReal)
         let cash : ℕ → ℝ := fun i =>
           (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩
              Ioc (u i : ℝ) (u (i + 1) : ℝ),
             ENNReal.ofReal (Real.exp (-(q * t)))
               ∂(dividendMeasure D ω)).toReal
         let post : ℕ → ℝ := fun i =>
           w (x + X.X (u i) ω - rightLimit D (u i) ω)
         let source : ℕ → ℝ := fun i =>
           V (x + X.X (u (i + 1)) ω - rightLimit D (u i) ω) -
           V (x + X.X (u i) ω - rightLimit D (u i) ω)
         0 < τ ω → ∃ k : ℕ, k ≤ m + 1 ∧ u k < τ ω ∧
           rightLimit D 0 ω +
             (∑ i ∈ Finset.range (m + 1), cash i) + post k ≤
           w x + (J ω - Comp ω + B ω) +
             max ((∑ i ∈ Finset.range k, source i) +
               (∑ i ∈ (Finset.range (m + 1)).filter
                 (fun i => u i < τ ω ∧ u (i + 1) = τ ω), cash i) -
               (J ω - Comp ω + B ω)) 0) ∧
        (let Y : ℝ≥0 → ℝ := fun t => Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t
         let Eω : Set (ℝ≥0 × ℝ) :=
           {p | p.1 ≤ τ ω ∧ Y p.1 ∈ Icc (a n) (b n) ∧ p.2 < 0}
         let K : ℝ≥0 × ℝ → ℝ := fun p =>
           if p.1 ≤ T then w (Y p.1 + p.2) - w (Y p.1) else 0
         let R : ℝ≥0 × ℝ → ℝ := fun p =>
           (1 : ℝ) * Real.exp (-(q * (p.1 : ℝ))) *
             (if p ∈ Eω then K p else 0)
         let Δ : ℝ≥0 → ℝ := fun v =>
           X.X v ω - Function.leftLim (fun z : ℝ≥0 => X.X z ω) v
         let u : ℕ → ℝ≥0 := fun i =>
           min (((min i (m + 1) : ℕ) : ℝ≥0) * (T / (m + 1))) (τ ω)
         let Fp : ℝ≥0 × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (R p)
         let Fm : ℝ≥0 × ℝ → ℝ≥0∞ := fun p =>
           ENNReal.ofReal ((-1 : ℝ) * Real.exp (-(q * (p.1 : ℝ))) *
             (if p ∈ Eω then K p else 0))
         J ω =
           (∑ i ∈ Finset.range (m + 1),
             ∑' v : ℝ≥0,
               if (0 < v ∧ Δ v ≠ 0) ∧ v ∈ Ioc (u i) (u (i + 1)) then
                 Fp (v, Δ v) else 0).toReal -
           (∑ i ∈ Finset.range (m + 1),
             ∑' v : ℝ≥0,
               if (0 < v ∧ Δ v ≠ 0) ∧ v ∈ Ioc (u i) (u (i + 1)) then
                 Fm (v, Δ v) else 0).toReal)) ∧
      Integrable (fun ω => J ω - Comp ω + B ω) P ∧
      (∫ ω, J ω - Comp ω + B ω ∂P) ≤ 0 := by sorry
