-- Prove2me | Theorems.hex_e7.hex_1b.Thm_Besicovitch_Example_ae_eventually_mem_avoid
-- name    : Besicovitch.Example.ae_eventually_mem_avoid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:00.276691+00:00
-- url     : https://prove2.me/theorems/e71b9018-fdc4-51a6-87ff-2fea2f73cc82
-- title:
--   Example: ae eventually mem avoid
-- statement:
--   Almost every point of a set on which `g` is Lipschitz eventually avoids the grid.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Density.lean#L88-L123
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Density.lean#L88-L123

module
public import Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.ae_eventually_mem_avoid {L : ℝ≥0} {A : Set ℝ}
    (hg : LipschitzOnWith L besicovitchFun A) :
    ∀ᵐ x ∂(volume.restrict A), ∀ᶠ n in atTop, x ∈ avoid (L : ℝ) n := by sorry
