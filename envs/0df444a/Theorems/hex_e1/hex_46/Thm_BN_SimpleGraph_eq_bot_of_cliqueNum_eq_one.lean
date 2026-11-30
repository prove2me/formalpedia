-- Prove2me | Theorems.hex_e1.hex_46.Thm_BN_SimpleGraph_eq_bot_of_cliqueNum_eq_one
-- name    : BN.SimpleGraph.eq_bot_of_cliqueNum_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:16.218779+00:00
-- url     : https://prove2.me/theorems/e1462044-01d5-40ad-8de9-06519a1aeaf8
-- title:
--   Simple Graph: eq bot of clique Num eq one
-- statement:
--   On a nonempty graph, clique number one forces the graph to be edgeless.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Graph.lean#L53-L59
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Graph.lean#L53-L59

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
set_option autoImplicit true
open BN
variable {V : Type*}
open BN.SimpleGraph
variable [Finite V]

theorem BN.SimpleGraph.eq_bot_of_cliqueNum_eq_one (G : SimpleGraph V) [Nonempty V]
    (hω : G.cliqueNum = 1) :
    G = ⊥ := by sorry
