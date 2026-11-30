-- Prove2me | Theorems.hex_fc.hex_63.Thm_measurableSet_posSimplex
-- name    : measurableSet_posSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:38:52.568528+00:00
-- url     : https://prove2.me/theorems/fc63b04d-9c42-4b8d-88cb-10f8cb77f37c
-- title:
--   measurable Set pos Simplex: measurable Set pos Simplex
-- statement:
--   A positive simplex is measurable.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L265-L275
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L265-L275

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

theorem measurableSet_posSimplex (α : Type*) [Fintype α] (r : ℝ) :
    MeasurableSet (posSimplex α r) := by sorry
