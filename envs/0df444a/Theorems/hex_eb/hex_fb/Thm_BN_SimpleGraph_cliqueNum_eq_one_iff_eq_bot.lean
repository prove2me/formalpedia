-- Prove2me | Theorems.hex_eb.hex_fb.Thm_BN_SimpleGraph_cliqueNum_eq_one_iff_eq_bot
-- name    : BN.SimpleGraph.cliqueNum_eq_one_iff_eq_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:02.947686+00:00
-- url     : https://prove2.me/theorems/ebfbb44e-61f0-4dc6-89db-f98fb3896236
-- title:
--   Simple Graph: clique Num eq one iff eq bot
-- statement:
--   On a nonempty graph, clique number is one exactly in the edgeless case.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Graph.lean#L62-L74
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Graph.lean#L62-L74

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
set_option autoImplicit true
open BN
variable {V : Type*}
open BN.SimpleGraph
variable [Finite V]

theorem BN.SimpleGraph.cliqueNum_eq_one_iff_eq_bot (G : SimpleGraph V) [Nonempty V] :
    G.cliqueNum = 1 ↔ G = ⊥ := by sorry
