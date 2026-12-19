-- Prove2me | Theorems.hex_e5.hex_81.Thm_Erdos617_local_cap
-- name    : Erdos617.local_cap
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:14.55785+00:00
-- url     : https://prove2.me/theorems/e581f966-bace-58bf-9df3-46373fabb494
-- title:
--   Six neighbours span at most ten edges
-- statement:
--   In an admissible set, if $v$ has exactly six neighbours, they span at most ten edges ($P \le 20$).
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Tools.lean#L297-L307

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.local_cap {v : V} {W : Finset V} (hA : Adm G W) (hv : v ∈ W) (hd : dg G v W = 6) :
    P G (nb G v W) ≤ 20 := by sorry
