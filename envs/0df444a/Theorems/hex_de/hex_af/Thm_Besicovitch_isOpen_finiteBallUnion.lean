-- Prove2me | Theorems.hex_de.hex_af.Thm_Besicovitch_isOpen_finiteBallUnion
-- name    : Besicovitch.isOpen_finiteBallUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:40.850382+00:00
-- url     : https://prove2.me/theorems/deaf15d6-5f32-504b-ba25-c064d255707a
-- title:
--   Besicovitch: is Open finite Ball Union
-- statement:
--   A finite ball union is open.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L47-L49
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L47-L49

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {X ι : Type*} [PseudoMetricSpace X]

theorem Besicovitch.isOpen_finiteBallUnion {support : Finset ι} (center : support → X)
    (radius : support → ℝ) : IsOpen (finiteBallUnion support center radius) := by sorry
