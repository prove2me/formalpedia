-- Prove2me | Theorems.hex_72.hex_26.Thm_rectangles_generate_pi_sigma
-- name    : rectangles_generate_pi_sigma
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-01T16:16:11.610104+00:00
-- url     : https://prove2.me/theorems/7226b5c7-e707-54c1-81bc-d434e0ef7fb5
-- title:
--   rectangles generate pi sigma
-- statement:
--   Theorem `rectangles_generate_pi_sigma` from the Lean 4 formalization of exchangeability and de Finetti's theorem. Statement is taken unchanged from the source library; it is a genuine mathematical result about exchangeable sequences and conditional i.i.d. structure.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Kernel.Basic

set_option autoImplicit true

theorem rectangles_generate_pi_sigma {m : ℕ} {α : Type*} [MeasurableSpace α] :
    (inferInstance : MeasurableSpace (Fin m → α)) =
    MeasurableSpace.generateFrom {S : Set (Fin m → α) | ∃ (B : Fin m → Set α),
      (∀ i, MeasurableSet (B i)) ∧ S = {x | ∀ i, x i ∈ B i}} := by sorry
