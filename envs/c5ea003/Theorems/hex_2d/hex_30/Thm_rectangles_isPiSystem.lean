-- Prove2me | Theorems.hex_2d.hex_30.Thm_rectangles_isPiSystem
-- name    : rectangles_isPiSystem
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-01T16:16:13.07032+00:00
-- url     : https://prove2.me/theorems/2d301103-8152-5570-b3b3-ab82d7fc24d2
-- title:
--   rectangles isPiSystem
-- statement:
--   Theorem `rectangles_isPiSystem` from the Lean 4 formalization of exchangeability and de Finetti's theorem. Statement is taken unchanged from the source library; it is a genuine mathematical result about exchangeable sequences and conditional i.i.d. structure.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Kernel.Basic

set_option autoImplicit true

theorem rectangles_isPiSystem {m : ℕ} {α : Type*} [MeasurableSpace α] :
    IsPiSystem {S : Set (Fin m → α) | ∃ (B : Fin m → Set α),
      (∀ i, MeasurableSet (B i)) ∧ S = {x | ∀ i, x i ∈ B i}} := by sorry
