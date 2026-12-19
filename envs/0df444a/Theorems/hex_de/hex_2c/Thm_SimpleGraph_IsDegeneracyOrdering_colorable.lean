-- Prove2me | Theorems.hex_de.hex_2c.Thm_SimpleGraph_IsDegeneracyOrdering_colorable
-- name    : SimpleGraph.IsDegeneracyOrdering.colorable
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:00.626521+00:00
-- url     : https://prove2.me/theorems/de2cfaf1-70ca-5fbb-b09a-a30d061b0cb5
-- title:
--   Greedy colouring along a degeneracy ordering
-- statement:
--   A graph with a $d$-degeneracy ordering is $(d+1)$-colourable.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L517-L586

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.IsDegeneracyOrdering.colorable {d n : ℕ} {G : SimpleGraph V} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d ord) : G.Colorable (d + 1) := by sorry
