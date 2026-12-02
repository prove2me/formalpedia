-- Prove2me | Theorems.hex_ef.hex_19.Thm_Besicovitch_Example_besicovitchFun_sub_eq
-- name    : Besicovitch.Example.besicovitchFun_sub_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:29.707626+00:00
-- url     : https://prove2.me/theorems/ef1959a3-688d-58f2-90cb-d95ce47a7df4
-- title:
--   Example: besicovitch Fun sub eq
-- statement:
--   The difference of `g` at two points, with the first `n` levels separated off.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L215-L232
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L215-L232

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

theorem Besicovitch.Example.besicovitchFun_sub_eq (n : ℕ) (x y : ℝ) :
    besicovitchFun x - besicovitchFun y =
      (∑ m ∈ range n, (squareWave (m + 1) x - squareWave (m + 1) y)) +
        ∑' m : ℕ, (squareWave (n + 1 + m) x - squareWave (n + 1 + m) y) := by sorry
