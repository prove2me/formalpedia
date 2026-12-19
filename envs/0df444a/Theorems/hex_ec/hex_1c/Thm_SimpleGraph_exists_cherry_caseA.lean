-- Prove2me | Theorems.hex_ec.hex_1c.Thm_SimpleGraph_exists_cherry_caseA
-- name    : SimpleGraph.exists_cherry_caseA
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:06.988704+00:00
-- url     : https://prove2.me/theorems/ec1c32cf-5311-5c03-b7af-de25d0103f66
-- title:
--   A cherry when some vertex-deleted subgraph is 2-connected
-- statement:
--   In a connected $k$-regular $K_{k+1}$-free graph where $G - u$ is 2-connected, there are $r, x, y$ with $x, y$ non-adjacent neighbours of $r$ and $G - \{x,y\}$ connected.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L998-L1042

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.exists_cherry_caseA [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hconn : G.Connected) (hreg : ∀ v, G.degree v = k)
    (hclique : G.CliqueFree (k + 1)) {u : V}
    (hH2 : ∀ w : ({u}ᶜ : Set V), ((G.induce ({u}ᶜ : Set V)).induce ({w}ᶜ)).Connected) :
    ∃ r x y : V, G.Adj r x ∧ G.Adj r y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G.induce ({x, y}ᶜ : Set V)).Connected := by sorry
