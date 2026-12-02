-- Prove2me | Theorems.hex_f2.hex_8a.Thm_Besicovitch_Example_survivors_subset_Icc
-- name    : Besicovitch.Example.survivors_subset_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:07.885741+00:00
-- url     : https://prove2.me/theorems/f28a773a-47c5-58ef-9e1e-a8652640c763
-- title:
--   Example: survivors subset Icc
-- statement:
--   The survivors lie in `[0, 1]`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L305-L308
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L305-L308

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

theorem Besicovitch.Example.survivors_subset_Icc (L : ℝ) (N : ℕ) (n : ℕ) : survivors L N n ⊆ Icc 0 1 := by sorry
