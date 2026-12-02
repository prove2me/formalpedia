-- Prove2me | Theorems.hex_ef.hex_f4.Thm_Besicovitch_Example_volume_Icc_inter_iInter_avoid_eq_zero
-- name    : Besicovitch.Example.volume_Icc_inter_iInter_avoid_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:27.161135+00:00
-- url     : https://prove2.me/theorems/eff4a7b7-5f9d-542a-bfd3-8df6839b85e5
-- title:
--   Example: volume Icc inter i Inter avoid eq zero
-- statement:
--   **The two-sided avoiders are null.** The points of `[0, 1]` at distance at least
--   `margin L n` from every level-`n` grid point, for all `n ≥ N`, form a null set.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L380-L401
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L380-L401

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

theorem Besicovitch.Example.volume_Icc_inter_iInter_avoid_eq_zero (L : ℝ) (hL : 0 ≤ L) (N : ℕ) :
    volume (Icc (0:ℝ) 1 ∩ ⋂ n : ℕ, avoid L (N + n)) = 0 := by sorry
