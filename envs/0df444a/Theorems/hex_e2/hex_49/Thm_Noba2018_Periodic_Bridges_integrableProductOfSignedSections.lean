-- Prove2me | Theorems.hex_e2.hex_49.Thm_Noba2018_Periodic_Bridges_integrableProductOfSignedSections
-- name    : Noba2018.Periodic.Bridges.integrableProductOfSignedSections
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:24:59.471003+00:00
-- url     : https://prove2.me/theorems/e2490b58-0de6-5840-b238-40a6b44d9aa1
-- title:
--   Product integrability from signed fibres and their real integrals
-- statement:
--   For a fixed-sign fibre its integral of norms is the norm of its integral; apply the exact product integrability criterion.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Filter
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.integrableProductOfSignedSections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (K : α × β → ℝ)
    (hM : AEStronglyMeasurable K (μ.prod ν))
    (hFib : ∀ᵐ z ∂ν, Integrable (fun x => K (x,z)) μ)
    (hSign : ∀ᵐ z ∂ν,
      (∀ᵐ x ∂μ, 0 ≤ K (x,z)) ∨ (∀ᵐ x ∂μ, K (x,z) ≤ 0))
    (hOut : Integrable (fun z => ∫ x, K (x,z) ∂μ) ν) :
    Integrable K (μ.prod ν) := by sorry
