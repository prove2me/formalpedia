-- Prove2me | Theorems.hex_e3.hex_b2.Thm_UnitaryProducts_Prose_rounded_clock_cell_quarter
-- name    : UnitaryProducts.Prose.rounded_clock_cell_quarter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:00:13.211529+00:00
-- url     : https://prove2.me/theorems/e3b286a2-d562-508f-86ad-fc242988155d
-- title:
--   Prose: rounded clock cell quarter
-- statement:
--   Section 4's Duhamel computation: every integer cell has area one quarter.
--   Periodicity gives the stronger identity for every real left endpoint.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L52-L56
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L52-L56

module
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
set_option autoImplicit true
@[expose] public section
public section
open Real Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.rounded_clock_cell_quarter (k : ℝ) :
    (∫ t in k..k + 1, |t - (⌊t + 1 / 2⌋ : ℝ)|) = 1 / 4 := by sorry
