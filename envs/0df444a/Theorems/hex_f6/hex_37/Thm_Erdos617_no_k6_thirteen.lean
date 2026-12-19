-- Prove2me | Theorems.hex_f6.hex_37.Thm_Erdos617_no_k6_thirteen
-- name    : Erdos617.no_k6_thirteen
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:05.447478+00:00
-- url     : https://prove2.me/theorems/f63700ed-8e5b-50c4-8607-7dc03294049e
-- title:
--   Thirteen vertices, alpha at most 2: no K6
-- statement:
--   An admissible 13-vertex set with independence number at most 2 contains no $K_6$.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Big.lean#L101-L117

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.no_k6_thirteen {C : Finset V} (hA : Adm G C) (hc : C.card = 13) (hα : AlphaLe G C 2) :
    ¬ HasK6 G C := by sorry
