-- Prove2me | Theorems.hex_61.hex_79.Thm_Exchangeability_Tail_iInf_comap_eq_comap_iInf_of_surjective
-- name    : Exchangeability.Tail.iInf_comap_eq_comap_iInf_of_surjective
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-01T16:16:08.103839+00:00
-- url     : https://prove2.me/theorems/61799dea-caf6-5180-beca-008550706c84
-- title:
--   Exchangeability.Tail.iInf comap eq comap iInf of surjective
-- statement:
--   Theorem `Exchangeability.Tail.iInf_comap_eq_comap_iInf_of_surjective` from the Lean 4 formalization of exchangeability and de Finetti's theorem. Statement is taken unchanged from the source library; it is a genuine mathematical result about exchangeable sequences and conditional i.i.d. structure.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.MeasureSpace

set_option autoImplicit true

theorem Exchangeability.Tail.iInf_comap_eq_comap_iInf_of_surjective
    {ι : Type*} [Nonempty ι] {α β : Type*} {f : α → β}
    (hf : Function.Surjective f)
    (m : ι → MeasurableSpace β) :
  iInf (fun i => MeasurableSpace.comap f (m i))
    = MeasurableSpace.comap f (iInf m) := by sorry
