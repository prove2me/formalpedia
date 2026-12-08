-- Prove2me | Theorems.hex_db.hex_b8.Thm_Noba2018_Periodic_tiltedEndpointBalance
-- name    : Noba2018.Periodic.tiltedEndpointBalance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:17.305338+00:00
-- url     : https://prove2.me/theorems/dbb8ada3-6ab7-5fa1-841c-04893a950b06
-- title:
--   tilted Endpoint Balance
-- statement:
--   tilted Endpoint Balance for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- Finite-interval integration by parts down to the possibly singular origin
of a nondecreasing scale. No finite right derivative at zero is needed. -/

theorem Noba2018.Periodic.tiltedEndpointBalance (W D : ℝ → ℝ) (θ b : ℝ) (hb : 0 ≤ b)
    (hW : ContinuousOn W (Ici 0)) (hD : ∀ u > 0, HasDerivAt W (D u) u)
    (hDpos : ∀ u > 0, 0 ≤ D u) :
    IntervalIntegrable D volume 0 b ∧
    W 0+(∫ u in (0 : ℝ)..b, Real.exp (-θ*u)*D u) =
    Real.exp (-θ*b)*W b+θ*(∫ u in (0 : ℝ)..b, Real.exp (-θ*u)*W u) := by sorry
