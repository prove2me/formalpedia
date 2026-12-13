-- Prove2me | Theorems.hex_f3.hex_87.Thm_RefractedLevy2010_Bridges_compactOccupationDensityLimit
-- name    : RefractedLevy2010.Bridges.compactOccupationDensityLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:11:37.010254+00:00
-- url     : https://prove2.me/theorems/f387f38c-c6b2-5c5f-b23c-6930087a47fd
-- title:
--   A compactly supported occupation density passes to the limit
-- statement:
--   Use bounded dominated convergence on each Borel set intersected with the compact support, preserving nonnegativity.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.compactOccupationDensityLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞) (q : ℝ) (qn : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (M : Set ℝ) (hM : MeasurableSet M) (hMF : volume M < ⊤)
    (hF : ∀ n, HasDensity P U (qn n) T (F n)) (hfm : Measurable f)
    (hOff : ∀ y ∉ M, f y = 0 ∧ ∀ n, F n y = 0)
    (hL : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (hB : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y, F n y ≤ C)
    (hOL : ∀ B : Set ℝ, MeasurableSet B →
      Tendsto (fun n => occupation P U (qn n) T B) atTop (𝓝 (occupation P U q T B))) :
    HasDensity P U q T f  := by sorry
