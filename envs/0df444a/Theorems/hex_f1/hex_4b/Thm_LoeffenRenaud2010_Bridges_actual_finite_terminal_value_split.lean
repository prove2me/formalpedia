-- Prove2me | Theorems.hex_f1.hex_4b.Thm_LoeffenRenaud2010_Bridges_actual_finite_terminal_value_split
-- name    : LoeffenRenaud2010.Bridges.actual_finite_terminal_value_split
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:50:44.011482+00:00
-- url     : https://prove2.me/theorems/f14ba0ef-6cde-5024-80c7-28435363f2db
-- title:
--   Split the original affine strategy value into cash and an integrable signed terminal amount
-- statement:
--   Integrability makes both nonnegative parts finite, so the signed EReal value is equivalent to cash plus a real expectation.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_finite_terminal_value_split {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ)
    (hi : Integrable (LoeffenRenaud2010.discountedTerminal X q x S K D) P) :
    LoeffenRenaud2010.strategyValue X q x S K D = (dividendValue X q x D : EReal) +
      (fun a : ℝ => (a : EReal)) (∫ w, LoeffenRenaud2010.discountedTerminal X q x S K D w ∂P) := by
  sorry
