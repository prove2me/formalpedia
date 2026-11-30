-- Prove2me | Theorems.hex_e3.hex_f4.Thm_BN_adjMatrix_quadratic_smul
-- name    : BN.adjMatrix_quadratic_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:40:36.742456+00:00
-- url     : https://prove2.me/theorems/e3f4dece-26d2-56ca-b524-7055e665ce53
-- title:
--   BN: adj Matrix quadratic smul
-- statement:
--   The BN construction uses the adj Matrix quadratic smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L400-L403
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L400-L403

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
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V]

theorem BN.adjMatrix_quadratic_smul (c : ℝ) (y : V → ℝ) :
    (c • y) ⬝ᵥ G.adjMatrix ℝ *ᵥ (c • y) =
      c ^ 2 * (y ⬝ᵥ G.adjMatrix ℝ *ᵥ y) := by sorry
