-- Prove2me | Theorems.hex_e7.hex_28.Thm_volume_posSimplexFin_zero
-- name    : volume_posSimplexFin_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:43.341641+00:00
-- url     : https://prove2.me/theorems/e728738f-10e1-42e3-94c0-c1a90cca8142
-- title:
--   volume pos Simplex Fin zero: volume pos Simplex Fin zero
-- statement:
--   The volume formula for the zero-dimensional positive simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L42-L45
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L42-L45

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section

theorem volume_posSimplexFin_zero (r : ℝ) (hr : 0 ≤ r) :
    volume (posSimplexFin 0 r) = ENNReal.ofReal r ^ 0 / Nat.factorial 0 := by sorry
