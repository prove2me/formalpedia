-- Prove2me | Theorems.hex_ea.hex_33.Thm_Noba2021_Bridges_independentMarkTimeAETransfer
-- name    : Noba2021.Bridges.independentMarkTimeAETransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:46.207665+00:00
-- url     : https://prove2.me/theorems/ea33e0ce-0d9e-532c-816c-069bc227de37
-- title:
--   Independent first-mark time almost-sure transfer
-- statement:
--   Transfer an almost-sure property at the arrival time through the exact product law.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.independentMarkTimeAETransfer {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure Ξ) [IsProbabilityMeasure R]
    (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (T J : Ξ → ℝ) (hT : AEMeasurable T R) (hJ : AEMeasurable J R)
    (hLaw : R.map (fun ω => (T ω,J ω))=ρ.prod μ)
    (p : Ω×ℝ → Prop) (h : ∀ᵐ w ∂P.prod ρ,p w) :
    ∀ᵐ w ∂P.prod R,p (w.1,T w.2) := by sorry
