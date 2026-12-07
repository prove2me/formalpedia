-- Prove2me | Theorems.hex_e9.hex_6b.Thm_Kyprianou_Ch10_Bridges_positive_conditioning_potential_transfer
-- name    : Kyprianou.Ch10.Bridges.positive_conditioning_potential_transfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:57:44.72359+00:00
-- url     : https://prove2.me/theorems/e96b6683-62d3-5282-9e97-88d6069ea80b
-- title:
--   An actual killed occupation law transfers to weighted tests
-- statement:
--   Restrict the product of time and path measures by the killing event, identify the pushforward on all measurable sets, and integrate the desired test.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal

theorem Kyprianou.Ch10.Bridges.positive_conditioning_potential_transfer {I Ω S : Type} [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace S]
    (M : Measure I) [SFinite M] (P : Measure Ω) [SFinite P]
    (v : I × Ω → S) (hv : Measurable v)
    (D : Set (I × Ω)) (hD : MeasurableSet D)
    (ν : Measure S)
    (hν : ∀ A : Set S, MeasurableSet A →
      (∫⁻ t, (P.restrict {w | (t,w) ∈ D}) ((v ∘ (fun w => (t,w))) ⁻¹' A) ∂M) = ν A)
    (g : S → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t, ∫⁻ w in {w | (t,w) ∈ D}, g (v (t,w)) ∂P ∂M) = ∫⁻ z, g z ∂ν := by sorry
