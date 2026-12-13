-- Prove2me | Theorems.hex_ef.hex_a1.Thm_RefractedLevy2010_Bridges_bandDensityDiscountConvergence
-- name    : RefractedLevy2010.Bridges.bandDensityDiscountConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:10:04.983461+00:00
-- url     : https://prove2.me/theorems/efa1a006-3304-5061-a8c3-0289b2890bb7
-- title:
--   Refracted band densities converge as the discount varies
-- statement:
--   Use uniform scale convergence, integration by parts and an eventual common bound on the compact band.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem RefractedLevy2010.Bridges.bandDensityDiscountConvergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b a x q Q : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q) (hQ : q ≤ Q)
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (qn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n ∧ qn n ≤ Q) (hLim : Tendsto qn atTop (𝓝 q))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n)) :
    (∀ y, Tendsto (fun n => bandDensity (Wn n) (Vn n) δ b a x y) atTop
      (𝓝 (bandDensity W V δ b a x y))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y, bandDensity (Wn n) (Vn n) δ b a x y ≤ C  := by sorry
