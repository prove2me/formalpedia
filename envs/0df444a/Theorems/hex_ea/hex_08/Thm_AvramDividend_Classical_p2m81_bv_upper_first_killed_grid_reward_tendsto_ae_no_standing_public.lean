-- Prove2me | Theorems.hex_ea.hex_08.Thm_AvramDividend_Classical_p2m81_bv_upper_first_killed_grid_reward_tendsto_ae_no_standing_public
-- name    : AvramDividend.Classical.p2m81_bv_upper_first_killed_grid_reward_tendsto_ae_no_standing_public
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-22T00:45:50.887843+00:00
-- url     : https://prove2.me/theorems/ea0881e3-114c-4924-ae34-8b8e52d71d41
-- title:
--   Standing-free upper-first killed grid reward convergence
-- statement:
--   For a bounded-variation spectrally negative Levy process with a positive q-root, the history-killed ceiling grid reward converges almost surely to the exit payoff on upper-first exit before the cap.
-- source:
--   Adapted from exact accepted source of avram_ws01b_bv_upper_first_killed_grid_reward_tendsto_ae by replacing the Standing all-path convergence import with its positive-root no-Standing counterpart.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
open MeasureTheory Filter Set Topology
open AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.p2m81_bv_upper_first_killed_grid_reward_tendsto_ae_no_standing_public
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ) (hroot : X.ψ φ = q)
    (W : ℝ → ℝ)
    (hW : IsScaleFunction X q W) (hBV : X.BoundedVariation)
    (a x : ℝ) (ha : 0 < a) (hx0 : 0 ≤ x) (hxa : x ≤ a)
    (T : ℝ≥0) (mesh : ℕ → ℝ≥0)
    (hmesh : Tendsto mesh atTop (𝓝 0)) (hpos : ∀ n, 0 < mesh n)
    (K : ℕ → Ω → ℕ)
    (hK : ∀ n η, K n η = hittingBtwn
      (fun (j : ℕ) ξ => max
        (X.X ((j : ℝ≥0) * mesh n) ξ - (a-x))
        ((-x) - X.X ((j : ℝ≥0) * mesh n) ξ))
      (Set.Ioi (0 : ℝ)) 0 (Nat.ceil (T / mesh n)) η) :
    ∀ᵐ ω ∂P,
      twoSidedExitUpTime X (a-x) ω < twoSidedExitDownTime X (-x) ω →
      (twoSidedExitUpTime X (a-x) ω).toNNReal < T →
      Tendsto (fun n =>
        ({η : Ω | ∀ s : ℝ≥0,
          s ≤ min ((K n η : ℝ≥0) * mesh n) T → 0 ≤ x + X.X s η}).indicator
          (fun η => Real.exp (-(q * ((min ((K n η : ℝ≥0) * mesh n) T) : ℝ))) *
            W (x + X.X (min ((K n η : ℝ≥0) * mesh n) T) η)) ω)
        atTop (𝓝 (Real.exp (-(q * ((twoSidedExitUpTime X (a-x) ω).toNNReal : ℝ))) *
          W (x + X.X (twoSidedExitUpTime X (a-x) ω).toNNReal ω))) := by sorry
