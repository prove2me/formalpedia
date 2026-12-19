-- Prove2me | Theorems.hex_e2.hex_ad.Thm_Erdos617_H25
-- name    : Erdos617.H25
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:59.649501+00:00
-- url     : https://prove2.me/theorems/e2ad76d5-f7a0-5d58-bb55-5f689aa475b8
-- title:
--   25 vertices, alpha at most 4, at most 81 edges: a K6
-- statement:
--   An admissible 25-vertex set with independence number at most 4 and at most 81 edges contains a $K_6$ (Sneiderman's H25).
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Big.lean#L33-L58

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.H25 {W : Finset V} (hA : Adm G W) (hc : W.card = 25) (hα : AlphaLe G W 4)
    (hP : P G W ≤ 162) : HasK6 G W := by sorry
