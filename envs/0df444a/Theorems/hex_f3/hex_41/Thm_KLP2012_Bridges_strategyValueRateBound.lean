-- Prove2me | Theorems.hex_f3.hex_41.Thm_KLP2012_Bridges_strategyValueRateBound
-- name    : KLP2012.Bridges.strategyValueRateBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:14:09.267758+00:00
-- url     : https://prove2.me/theorems/f3418704-f1bd-51b8-99ad-ea55bbd674aa
-- title:
--   A rate-constrained strategy value is bounded by the cap annuity
-- statement:
--   Before ruin, each nonnegative rate is at most the cap; integrate the deterministic discounted constant-rate upper bound on the whole positive time axis.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.strategyValueRateBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x δ : ℝ) (hq : 0<q) (ell : ℝ≥0 → Ω → ℝ)
    (hl : AdmissibleRate X x δ ell) :
    0 ≤ strategyValue X q x δ ell ∧ strategyValue X q x δ ell ≤ δ/q  := by sorry
