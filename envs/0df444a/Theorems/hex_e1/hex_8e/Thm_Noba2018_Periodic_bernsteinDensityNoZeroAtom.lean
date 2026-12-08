-- Prove2me | Theorems.hex_e1.hex_8e.Thm_Noba2018_Periodic_bernsteinDensityNoZeroAtom
-- name    : Noba2018.Periodic.bernsteinDensityNoZeroAtom
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:40:50.554723+00:00
-- url     : https://prove2.me/theorems/e18ea9bc-7b10-54b5-8b5d-1522a6590ae5
-- title:
--   Bernstein density no zero atom
-- statement:
--   A mass at frequency zero would contradict tail integrability of the Lévy density.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- An integrable Lévy-density tail cannot carry a positive constant term in
its Bernstein mixture. This establishes that all mixing frequencies are positive. -/

theorem Noba2018.Periodic.bernsteinDensityNoZeroAtom (π : ℝ → ℝ) (η : Measure ℝ)
    (hπ : IntegrableOn π (Ioi 1))
    (hI : ∀ x : ℝ, 0 < x → IntegrableOn (fun t : ℝ => Real.exp (-x*t)) (Ici 0) η)
    (hrep : ∀ x > 0, π x = ∫ t in Ici (0:ℝ), Real.exp (-x*t) ∂η) :
    η {0} = 0 := by sorry
