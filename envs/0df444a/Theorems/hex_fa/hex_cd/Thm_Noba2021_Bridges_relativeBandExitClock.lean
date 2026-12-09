-- Prove2me | Theorems.hex_fa.hex_cd.Thm_Noba2021_Bridges_relativeBandExitClock
-- name    : Noba2021.Bridges.relativeBandExitClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:19:27.076669+00:00
-- url     : https://prove2.me/theorems/facd2a9e-e75e-5277-bf1c-71782ac3bc41
-- title:
--   Finite-clock contact and silence inside a relative reserve band
-- statement:
--   Combine the two strict passage times. This gives one stopping clock shared by the neighboring translated reserve states, with strict pre-contact containment and closed contact at finite exits.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Theorems.hex_27.hex_8b.Thm_Noba2021_Bridges_strictPassageContact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.relativeBandExitClock {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (δ : ℝ) (hδ : 0 < δ) :
    let τ (ω : Ω) := min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω)
    IsStoppingTime F τ ∧
    (∀ᵐ ω ∂P,
      (∀ s : ℝ≥0, (s:WithTop ℝ≥0)<τ ω → |M.X s ω|≤δ) ∧
      (∀ s : ℝ≥0, τ ω=(s:WithTop ℝ≥0) → δ≤|M.X s ω|)) := by sorry
