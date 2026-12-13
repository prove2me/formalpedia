-- Prove2me | Theorems.hex_ed.hex_9a.Thm_RefractedLevy2010_Bridges_jointlyMeasurablePicardIteration
-- name    : RefractedLevy2010.Bridges.jointlyMeasurablePicardIteration
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:21:55.998812+00:00
-- url     : https://prove2.me/theorems/ed9afc04-6e2d-5e5c-910f-31782a0828a7
-- title:
--   Joint measurability of feedback integral Picard iterates
-- statement:
--   For a jointly measurable driver, recursive integration of a measurable feedback rate gives jointly measurable corrections in time and outcome.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set

noncomputable section

theorem RefractedLevy2010.Bridges.jointlyMeasurablePicardIteration {Ω : Type*} [MeasurableSpace Ω]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F))
    (r : ℝ → ℝ) (hr : Measurable r) (δ : ℝ) :
    ∃ C : ℕ → ℝ → Ω → ℝ,
      (∀ n, Measurable (Function.uncurry (C n))) ∧
      (∀ s ω, C 0 s ω = 0) ∧
      ∀ n s ω, C (n+1) s ω = δ * ∫ t in (0 : ℝ)..s, r (F t ω - C n t ω)  := by sorry
