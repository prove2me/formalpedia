-- Prove2me | Theorems.hex_e1.hex_76.Thm_BN_mulVec_adjMatrix_dotProduct
-- name    : BN.mulVec_adjMatrix_dotProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:13:58.779389+00:00
-- url     : https://prove2.me/theorems/e17600b0-eb04-5de3-8408-c9d6a835ac6e
-- title:
--   BN: mul Vec adj Matrix dot Product
-- statement:
--   **MS01.** The adjacency quadratic form expands as a sum over edges.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L78-L82
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L78-L82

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

theorem BN.mulVec_adjMatrix_dotProduct (y : V → ℝ) :
    mulVec (G.adjMatrix ℝ) y ⬝ᵥ y =
      ∑ i, ∑ j, (if G.Adj i j then y i * y j else 0) := by sorry
