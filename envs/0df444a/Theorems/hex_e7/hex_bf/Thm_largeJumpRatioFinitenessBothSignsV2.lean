-- Prove2me | Theorems.hex_e7.hex_bf.Thm_largeJumpRatioFinitenessBothSignsV2
-- name    : largeJumpRatioFinitenessBothSignsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:29:34.229352+00:00
-- url     : https://prove2.me/theorems/e7bf4616-aad8-5c77-9c26-cb1f6fd12aba
-- title:
--   The positive and negative IID ratios respectively agree in finiteness with the corrected Lévy drift tests
-- statement:
--   Normalize the finite large-jump restriction. The fixed cutoff contributes a finite additive term to the integrated tail, and reflection preserves the cutoff and exchanges the two tests. Both denominators are bounded away from zero on the outer tails because the corresponding signed mark moment is infinite.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.2, Lévy–Itô construction and Erickson tail tests

import Theorems.hex_4c.hex_c8.Thm_Kyprianou_Ch07_Bridges_ratioIntegralFiniteUnderBoundedAdditiveDenominator
import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
open MeasureTheory Filter Set Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

theorem largeJumpRatioFinitenessBothSignsV2
    (Pi : Measure Real) (hM : Pi {z : Real | 1 ≤ |z|} < ⊤)
    (hU : HasUndefinedIIDMarkMean (((Pi.restrict {z : Real | 1 ≤ |z|}) univ)⁻¹ •
      Pi.restrict {z : Real | 1 ≤ |z|})) :
    let M := Pi.restrict {z : Real | 1 ≤ |z|}
    let F := (M univ)⁻¹ • M
    (iidPositiveRatioTest F < ⊤ ↔ negativeDriftTailTestV2 Pi < ⊤) ∧
    (iidNegativeRatioTest F < ⊤ ↔ positiveDriftTailTestV2 Pi < ⊤) := by
  sorry
