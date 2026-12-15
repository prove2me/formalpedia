-- Prove2me | Theorems.hex_ee.hex_1d.Thm_WassermanFaust_SignedGraph_cast_negCount_bypass
-- name    : WassermanFaust.SignedGraph.cast_negCount_bypass
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:33.880776+00:00
-- url     : https://prove2.me/theorems/ee1d99c0-67f9-595f-a48d-077b19613582
-- title:
--   If every cycle is positive, removing the closed detours of a walk (Walk.bypass) does not change the parity of its number of negative lines
-- statement:
--   If every cycle is positive, removing the closed detours of a walk (`Walk.bypass`) does not change the parity of its number of negative lines.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean#L111-L142

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.cast_negCount_bypass (hS : S.IsBalanced) [DecidableEq V] {u v : V}
    (p : S.graph.Walk u v) : (S.negCount p.bypass : ZMod 2) = S.negCount p := by sorry
