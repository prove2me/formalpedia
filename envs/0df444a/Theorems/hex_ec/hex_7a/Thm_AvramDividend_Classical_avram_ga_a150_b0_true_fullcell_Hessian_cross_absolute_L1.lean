-- Prove2me | Theorems.hex_ec.hex_7a.Thm_AvramDividend_Classical_avram_ga_a150_b0_true_fullcell_Hessian_cross_absolute_L1
-- name    : AvramDividend.Classical.avram_ga_a150_b0_true_fullcell_Hessian_cross_absolute_L1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-13T12:13:43.011208+00:00
-- url     : https://prove2.me/theorems/ec7ae225-2f99-4341-9c95-a172df3420d9
-- title:
--   Original Gaussian physically full pre-stop Hessian-weighted raw-centred cross has vanishing absolute expected L1
-- statement:
--   The expected absolute of the original physically full pre-stop source Gaussian Hessian-weighted raw-versus-centred square cross correction vanishes, with integrability at every grid order. It retains actual stopped source increments and the original compact positive C2 coefficient. This is the second analytic full-cell error obligation for ga134.
-- source:
--   Original Avram Gaussian b0d9951c root exact physically full source partition ga94, exact three-component ga130, Proved pointwise positive bound ga137 and abstract three-error positive L1 closure ga136.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_ga_a150_b0_true_fullcell_Hessian_cross_absolute_L1
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hSigmaNonzero : X.σ ≠ 0)
    (hNuZero : X.ν = 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hTopCap : C = ⊤)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (ρ : Ω → ℝ≥0)
    (hρstop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρle : ∀ ω, ρ ω ≤ τ ω) (j : ℕ)
    (hprefix : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t < ρ ω →
      (1 : ℝ) / ((j : ℝ) + 1) ≤ riskProcess X x D t ω ∧
      riskProcess X x D t ω ≤ x + ((j : ℝ) + 1)) :

    let Err : ℕ → Ω → ℝ := fun m ω =>
    let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
    let s : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
    let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
    let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
    let R : ℕ → ℝ := fun i => X.X (s i + Δ) ω - X.X (s i) ω
    let Z : ℕ → ℝ := fun i => R i - (Δ : ℝ) * X.c
    ∑ i ∈ Finset.range m,
      if s i < ρ ω ∧ s i + Δ ≤ ρ ω then
        E (s i) * (iteratedDeriv 2 w (Y (s i)) / 2) * (R i^2 - Z i^2) else 0
    (∀ m, Integrable (fun ω => |Err m ω|) P) ∧
    Tendsto (fun m => ∫ ω, |Err m ω| ∂P) atTop (nhds (0 : ℝ)) := by sorry
