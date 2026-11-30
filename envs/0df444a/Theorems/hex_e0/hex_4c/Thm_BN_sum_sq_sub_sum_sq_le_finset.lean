-- Prove2me | Theorems.hex_e0.hex_4c.Thm_BN_sum_sq_sub_sum_sq_le_finset
-- name    : BN.sum_sq_sub_sum_sq_le_finset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:09.008037+00:00
-- url     : https://prove2.me/theorems/e04c005b-4e0b-5d7d-b782-868261189bb1
-- title:
--   BN: sum sq sub sum sq le finset
-- statement:
--   The BN construction uses the sum sq sub sum sq le finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L50-L63
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L50-L63

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem BN.sum_sq_sub_sum_sq_le_finset {ι : Type*} (s : Finset ι) (y : ι → ℝ)
    (hk : 1 ≤ s.card) :
    (∑ i ∈ s, y i) ^ 2 - ∑ i ∈ s, y i ^ 2 ≤
      (1 - 1 / (s.card : ℝ)) * (∑ i ∈ s, y i) ^ 2 := by sorry
