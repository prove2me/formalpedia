-- Prove2me | Theorems.hex_df.hex_ad.Thm_Erdos274_ExpWeight_tsum_pi
-- name    : Erdos274.ExpWeight.tsum_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:15.969341+00:00
-- url     : https://prove2.me/theorems/dfadee76-7c9e-4ce6-a282-4f887da96630
-- title:
--   Exp Weight: tsum pi
-- statement:
--   A sum of products over `ι → ℕ` is the product of the coordinate sums.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L150-L158
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L150-L158

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}

theorem Erdos274.ExpWeight.tsum_pi (f : ι → ℕ → ℝ≥0∞) : ∑' z : ι → ℕ, ∏ i, f i (z i) = ∏ i, ∑' m, f i m := by sorry
