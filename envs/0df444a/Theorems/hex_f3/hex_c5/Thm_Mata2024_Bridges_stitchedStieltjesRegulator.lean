-- Prove2me | Theorems.hex_f3.hex_c5.Thm_Mata2024_Bridges_stitchedStieltjesRegulator
-- name    : Mata2024.Bridges.stitchedStieltjesRegulator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:49:22.748438+00:00
-- url     : https://prove2.me/theorems/f3c55557-cdbe-5d46-9666-f2441aa36ef2
-- title:
--   Construct a global regulator from its segment measures
-- statement:
--   The stitched measure has a monotone right-continuous cumulative function with exact completed and active segment amounts.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.stitchedStieltjesRegulator (A : ℕ → StieltjesFunction ℝ) (hA : ∀ n t, t < 0 → A n t = 0)
    (τ : ℕ → ℝ) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (N : ℝ → ℕ)
    (hN : ∀ t ≥ 0, τ (N t) ≤ t ∧ t < τ (N t+1)) :
    let μ := Measure.sum (fun n => ((A n).measure.restrict (Iio (τ (n+1)-τ n))).map (fun s => τ n+s))
    ∃ B : StieltjesFunction ℝ, (∀ t < 0, B t = 0) ∧ B.measure = μ ∧
      ∀ t ≥ 0, B t = (∑ n ∈ Finset.range (N t), leftLim (A n) (τ (n+1)-τ n)) +
        A (N t) (t-τ (N t)) := by sorry
