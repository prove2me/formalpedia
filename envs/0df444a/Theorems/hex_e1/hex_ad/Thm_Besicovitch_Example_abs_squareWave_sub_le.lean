-- Prove2me | Theorems.hex_e1.hex_ad.Thm_Besicovitch_Example_abs_squareWave_sub_le
-- name    : Besicovitch.Example.abs_squareWave_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:04.355626+00:00
-- url     : https://prove2.me/theorems/e1adee5a-2050-5025-bd33-e24be3dd8935
-- title:
--   Example: abs square Wave sub le
-- statement:
--   The Example construction uses the abs square Wave sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L234-L237
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L234-L237

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.abs_squareWave_sub_le (n : ℕ) (x y : ℝ) :
    |squareWave n x - squareWave n y| ≤ 2 * jumpHeight n := by sorry
