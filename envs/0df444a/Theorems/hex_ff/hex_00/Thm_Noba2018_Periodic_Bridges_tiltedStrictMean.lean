-- Prove2me | Theorems.hex_ff.hex_00.Thm_Noba2018_Periodic_Bridges_tiltedStrictMean
-- name    : Noba2018.Periodic.Bridges.tiltedStrictMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:05.975481+00:00
-- url     : https://prove2.me/theorems/ff00e895-ad23-5632-b529-ec38d038e8c9
-- title:
--   An increasing nonconstant scale has a strictly larger exponential mean
-- statement:
--   For a monotone scale that increases beyond the current reserve, its exponentially weighted mean strictly exceeds its value at that reserve.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.tiltedStrictMean (W : ℝ → ℝ) (θ b : ℝ) (hθ : 0 < θ) (hb : 0 ≤ b)
    (hMono : MonotoneOn W (Ici 0))
    (hgt : ∃ c ≥ b, W b < W c)
    (hi : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W (b+y)) (Ioi 0)) :
    W b < θ * ∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (b+y) := by sorry
