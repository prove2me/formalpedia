-- Prove2me | Theorems.hex_e7.hex_ec.Thm_BN_adjMatrix_quadratic_e_sub_e
-- name    : BN.adjMatrix_quadratic_e_sub_e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:37.010884+00:00
-- url     : https://prove2.me/theorems/e7ec8faa-0a43-5d22-b3c2-5abcbaeaf9e3
-- title:
--   BN: adj Matrix quadratic e sub e
-- statement:
--   The second-difference coefficient along a nonedge vanishes:
--   `Aᵢᵢ = Aⱼⱼ = Aᵢⱼ = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L123-L142
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L123-L142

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

theorem BN.adjMatrix_quadratic_e_sub_e {i j : V} (hij : ¬ G.Adj i j) (_hne : i ≠ j) :
    (e i - e j) ⬝ᵥ G.adjMatrix ℝ *ᵥ (e i - e j) = 0 := by sorry
