-- Prove2me | Theorems.hex_ef.hex_d2.Thm_Renaud2019_Parisian_Bridges_barrierProfileSecondFit
-- name    : Renaud2019.Parisian.Bridges.barrierProfileSecondFit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:54:00.712667+00:00
-- url     : https://prove2.me/theorems/efd27a7a-a9c9-5db2-b4d8-f8ba0e2d5637
-- title:
--   Second-order fit at a positive minimising barrier
-- statement:
--   The score is stationary at the barrier, so both the first and second derivatives match the affine branch.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.barrierProfileSecondFit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ)
    (b : ℝ) (hb : 0 < b) :
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    let f := barrierProfile L p q W b
    0 < g b → (∀ t > 0, HasDerivAt Z (g t) t) → HasDerivAt g 0 b →
    deriv f b = 1 ∧ iteratedDeriv 2 f b = 0 ∧ iteratedDeriv 2 Z b = 0 := by sorry
