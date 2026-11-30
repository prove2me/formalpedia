-- Prove2me | Theorems.hex_ec.hex_0d.Thm_MeasureTheory_isCompact_posSimplexFin_one
-- name    : MeasureTheory.isCompact_posSimplexFin_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:29.045503+00:00
-- url     : https://prove2.me/theorems/ec0d66ad-7b7c-58c1-9cac-8724fa6095d6
-- title:
--   Measure Theory: is Compact pos Simplex Fin one
-- statement:
--   The Measure Theory construction uses the is Compact pos Simplex Fin one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L45-L54
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L45-L54

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open MeasureTheory

theorem MeasureTheory.isCompact_posSimplexFin_one (n : ℕ) : IsCompact (posSimplexFin n 1) := by sorry
