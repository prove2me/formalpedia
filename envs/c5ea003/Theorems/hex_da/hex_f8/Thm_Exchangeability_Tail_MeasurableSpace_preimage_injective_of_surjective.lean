-- Prove2me | Theorems.hex_da.hex_f8.Thm_Exchangeability_Tail_MeasurableSpace_preimage_injective_of_surjective
-- name    : Exchangeability.Tail.MeasurableSpace.preimage_injective_of_surjective
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-01T16:16:08.073156+00:00
-- url     : https://prove2.me/theorems/daf8d45f-7208-5129-85b9-fd879215ed71
-- title:
--   Exchangeability.Tail.MeasurableSpace.preimage injective of surjective
-- statement:
--   Theorem `Exchangeability.Tail.MeasurableSpace.preimage_injective_of_surjective` from the Lean 4 formalization of exchangeability and de Finetti's theorem. Statement is taken unchanged from the source library; it is a genuine mathematical result about exchangeable sequences and conditional i.i.d. structure.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.MeasureSpace

set_option autoImplicit true

theorem Exchangeability.Tail.MeasurableSpace.preimage_injective_of_surjective {α β} {f : α → β}
    (hf : Function.Surjective f) :
  Function.Injective (fun (s : Set β) => f ⁻¹' s) := by sorry
