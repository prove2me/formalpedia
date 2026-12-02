-- Prove2me | Theorems.hex_a0.hex_53.Thm_MeasureTheory_Measure_bind_map_comm
-- name    : MeasureTheory.Measure.bind_map_comm
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-01T16:16:11.109158+00:00
-- url     : https://prove2.me/theorems/a053c2ac-7c2e-5fac-b2c6-7365e00afe7d
-- title:
--   MeasureTheory.Measure.bind map comm
-- statement:
--   Theorem `MeasureTheory.Measure.bind_map_comm` from the Lean 4 formalization of exchangeability and de Finetti's theorem. Statement is taken unchanged from the source library; it is a genuine mathematical result about exchangeable sequences and conditional i.i.d. structure.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Pi
import Definitions.hex_66.hex_ca.Def_Exchangeability_Contractability
import Definitions.hex_aa.hex_77.Def_Exchangeability_Probability_InfiniteProduct
import Definitions.hex_79.hex_90.Def_Exchangeability_Util_StrictMono

set_option autoImplicit true

theorem MeasureTheory.Measure.bind_map_comm {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {κ : Ω → Measure α} (hκ : Measurable κ) {f : α → β}
    (hf : Measurable f) :
    (μ.bind κ).map f = μ.bind (fun ω => (κ ω).map f) := by sorry
