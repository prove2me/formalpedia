-- Prove2me | Theorems.hex_e5.hex_8b.Thm_RefractedLevy2010_Bridges_roughDriverLevelAvoidance
-- name    : RefractedLevy2010.Bridges.roughDriverLevelAvoidance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:06:42.491742+00:00
-- url     : https://prove2.me/theorems/e58b89c9-ddcc-5c91-8944-14218b4bf188
-- title:
--   Small local concentration of path increments excludes level occupation
-- statement:
--   Lebesgue differentiation would make almost every point of a positive-mass level set have local occupation ratio one. The path increment ratio is an upper bound and has liminf zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open MeasureTheory Set Filter
open scoped Topology

theorem RefractedLevy2010.Bridges.roughDriverLevelAvoidance (F : ℝ → ℝ) (hF : Measurable F) (δ : ℝ) :
    (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      liminf (fun n : ℕ => ENNReal.ofReal (((n : ℝ)+1) *
        ∫ s in t..(t+1/((n : ℝ)+1)),
          if |F s - F t| ≤ δ*(s-t) then (1 : ℝ) else 0)) atTop = 0) →
    ∀ (C : ℝ → ℝ) (b : ℝ), Measurable C →
      (∀ t s : ℝ, 0 ≤ t → t ≤ s → 0 ≤ C s-C t ∧ C s-C t ≤ δ*(s-t)) →
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), F t-C t ≠ b  := by sorry
