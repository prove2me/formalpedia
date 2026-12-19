-- Prove2me | Theorems.hex_fa.hex_62.Thm_Erdos617_pair5
-- name    : Erdos617.pair5
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:43.417242+00:00
-- url     : https://prove2.me/theorems/fa62cc47-4d0d-5eb9-8659-eb00617ce5c4
-- title:
--   The degree-five step
-- statement:
--   The degree-five step shared by the 18- and 19-vertex lemmas: if $v$ has degree 5 (the minimum) and $p, q$ are non-adjacent neighbours of $v$, then $2(\mathrm{dg}(p,U)+\mathrm{dg}(q,U)) + 18 \le P(N) + 2\,\mathrm{cr}(N,U)$.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Small.lean#L45-L72

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.pair5 {W : Finset V} {v p q : V} (hv : v ∈ W) (hmin : ∀ x ∈ W, 5 ≤ dg G x W)
    (hp : p ∈ nb G v W) (hq : q ∈ nb G v W) (hpq : p ≠ q) (npq : ¬ G.Adj p q)
    (hd : dg G v W = 5) :
    2 * (dg G p (nn G v W) + dg G q (nn G v W)) + 18
      ≤ P G (nb G v W) + 2 * cr G (nb G v W) (nn G v W) := by sorry
