-- Prove2me | Theorems.hex_fc.hex_76.Thm_Besicovitch_Example_measurable_cellIndex
-- name    : Besicovitch.Example.measurable_cellIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:57.929394+00:00
-- url     : https://prove2.me/theorems/fc763296-7456-5ede-9604-3968b5d74e26
-- title:
--   Example: measurable cell Index
-- statement:
--   The Example construction uses the measurable cell Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Measurable.lean#L28-L29
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Measurable.lean#L28-L29

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.Floor
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter Topology
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.measurable_cellIndex (n : ℕ) : Measurable (cellIndex n) := by sorry
