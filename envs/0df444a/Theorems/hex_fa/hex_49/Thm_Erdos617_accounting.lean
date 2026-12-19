-- Prove2me | Theorems.hex_fa.hex_49.Thm_Erdos617_accounting
-- name    : Erdos617.accounting
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:11.55899+00:00
-- url     : https://prove2.me/theorems/fa49878f-ef31-51ca-ae10-ae92a821893d
-- title:
--   Edge accounting at a minimum-degree vertex
-- statement:
--   If $v$ has minimum degree $d$ in $W$ and $U$ is its non-neighbourhood, then $P(U) + 2d + d(d-1) \le P(W)$.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Tools.lean#L187-L200

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.accounting {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W) :
    P G (nn G v W) + 2 * dg G v W + dg G v W * (dg G v W - 1) ≤ P G W := by sorry
