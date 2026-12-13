-- Prove2me | Theorems.hex_ed.hex_3e.Thm_RefractedLevy2010_Bridges_boundedStopMarkFubini
-- name    : RefractedLevy2010.Bridges.boundedStopMarkFubini
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:05:59.700867+00:00
-- url     : https://prove2.me/theorems/ed3eae5f-3cee-5d99-a733-ba930a796464
-- title:
--   Fubini for bounded discounted lower-crossing scale marks
-- statement:
--   Monotone scales are uniformly bounded at the stopped state on the finite test rectangle.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
noncomputable section

theorem RefractedLevy2010.Bridges.boundedStopMarkFubini {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (D : Set ℝ) (hD : MeasurableSet D) (hFin : volume D < ⊤) (hDpos : D ⊆ Ici 0)
    (A : Set Ω) (hA : MeasurableSet A) (E Y p : Ω → ℝ) (hE : Measurable E)
    (hY : Measurable Y) (G : ℝ → ℝ) (hG : Measurable G) (hMon : Monotone G)
    (hG0 : ∀ x, 0 ≤ G x) (C b : ℝ)
    (hEb : ∀ ω ∈ A, 0 ≤ E ω ∧ E ω ≤ 1) (hYb : ∀ ω ∈ A, Y ω ≤ b)
    (hEq : ∀ ω ∈ A, p ω = C*G (Y ω) - ∫ y in D, G (Y ω-y)) :
    (∫ ω in A,E ω*p ω ∂P) =
      C*(∫ ω in A,E ω*G (Y ω) ∂P) -
        ∫ y in D, ∫ ω in A,E ω*G (Y ω-y) ∂P  := by sorry
