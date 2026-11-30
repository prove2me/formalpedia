-- Prove2me | Theorems.hex_fd.hex_a0.Thm_BN_turanFactor_pos
-- name    : BN.turanFactor_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:18.284878+00:00
-- url     : https://prove2.me/theorems/fda0e632-585c-4f05-a842-822bf619dcd4
-- title:
--   BN: turan Factor pos
-- statement:
--   The Turán coefficient is positive when the clique number is at least two.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Graph.lean#L90-L96
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Graph.lean#L90-L96

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
set_option autoImplicit true
open BN
variable {V : Type*}

theorem BN.turanFactor_pos (G : SimpleGraph V) (hω : 2 ≤ G.cliqueNum) :
    0 < turanFactor G := by sorry
