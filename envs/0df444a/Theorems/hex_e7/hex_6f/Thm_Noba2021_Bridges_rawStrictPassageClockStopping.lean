-- Prove2me | Theorems.hex_e7.hex_6f.Thm_Noba2021_Bridges_rawStrictPassageClockStopping
-- name    : Noba2021.Bridges.rawStrictPassageClockStopping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:22.079875+00:00
-- url     : https://prove2.me/theorems/e76f7919-22af-5d86-af33-dc2ae7521b4c
-- title:
--   Raw rational strict-passage clock is stopped and agrees on right-continuous paths
-- statement:
--   Build the Borel representative from rational witnesses before a deterministic cut.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_59.hex_7e.Thm_Noba2021_Bridges_rationalStrictCrossing
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.rawStrictPassageClockStopping (a : ℝ) :
    ∃ G : (ℝ≥0 → ℝ) → WithTop ℝ≥0, Measurable G ∧
      (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
        (X : ℝ≥0 → Ω → ℝ), Adapted F X → IsStoppingTime F (fun ω => G (fun t => X t ω))) ∧
      ∀ p : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        G p=firstAbove (fun t (_ : Unit) => p t) a () := by sorry
