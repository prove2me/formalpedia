-- Prove2me | Theorems.hex_e3.hex_83.Thm_RefractedLevy2010_Bridges_jointCadlagEvaluation
-- name    : RefractedLevy2010.Bridges.jointCadlagEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:09:38.673107+00:00
-- url     : https://prove2.me/theorems/e3830d17-ab2c-51e2-8023-28aea2a62914
-- title:
--   Measurable time and right-continuous path evaluation
-- statement:
--   Use measurable countable dyadic coordinate evaluations, and take the measurable extended-real limsup agreeing with every right-continuous path value.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.jointCadlagEvaluation :
    ∃ E : ℝ≥0 × (ℝ≥0 → ℝ) → ℝ, Measurable E ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) → ∀ t, E (t,f) = f t  := by sorry
