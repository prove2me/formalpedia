-- Prove2me | Theorems.hex_eb.hex_b9.Thm_Besicovitch_Example_tendsto_volume_survivors
-- name    : Besicovitch.Example.tendsto_volume_survivors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:20.045848+00:00
-- url     : https://prove2.me/theorems/ebb9e726-3343-5ff5-8361-8156020c38c8
-- title:
--   Example: tendsto volume survivors
-- statement:
--   The measure of the survivors tends to zero.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L357-L374
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L357-L374

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.tendsto_volume_survivors {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun n ↦ (volume (survivors L N n)).toReal) atTop (𝓝 0) := by sorry
