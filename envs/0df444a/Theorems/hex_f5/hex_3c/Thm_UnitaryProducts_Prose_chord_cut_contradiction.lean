-- Prove2me | Theorems.hex_f5.hex_3c.Thm_UnitaryProducts_Prose_chord_cut_contradiction
-- name    : UnitaryProducts.Prose.chord_cut_contradiction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:20:20.303934+00:00
-- url     : https://prove2.me/theorems/f53c5aae-1652-5684-bf3e-5286fdc3f7ed
-- title:
--   Prose: chord cut contradiction
-- statement:
--   Section 4, the contradiction proof for the chord: zero imaginary part forces a
--   positive real part (unless `u = 0`, when the chord is `1`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L329-L342
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L329-L342

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
open UnitaryProducts.Prose

theorem UnitaryProducts.Prose.chord_cut_contradiction {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (him : (1 + u • (z - 1)).im = 0) :
    (u = 0 ∨ (0 < u ∧ z.im = 0 ∧ 0 < z.re)) ∧
      0 < (1 + u • (z - 1)).re := by sorry
