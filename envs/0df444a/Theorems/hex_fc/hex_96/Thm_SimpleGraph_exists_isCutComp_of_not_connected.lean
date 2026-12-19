-- Prove2me | Theorems.hex_fc.hex_96.Thm_SimpleGraph_exists_isCutComp_of_not_connected
-- name    : SimpleGraph.exists_isCutComp_of_not_connected
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:06.016293+00:00
-- url     : https://prove2.me/theorems/fc9654d4-443f-5cb5-bb00-b74c82dba660
-- title:
--   A cut vertex gives a cut component
-- statement:
--   If removing $c$ disconnects $H$, every $w \ne c$ lies in a component of $H - c$ separated by $c$.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L902-L947

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.exists_isCutComp_of_not_connected [Finite V] {H : SimpleGraph V}
    {c w : V} (hwc : w ≠ c) (hnc : ¬ (H.induce ({c}ᶜ : Set V)).Connected) :
    ∃ S : Finset V, w ∈ S ∧ IsCutComp H c S := by sorry
