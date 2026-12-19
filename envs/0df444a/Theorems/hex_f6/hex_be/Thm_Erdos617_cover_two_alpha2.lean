-- Prove2me | Theorems.hex_f6.hex_be.Thm_Erdos617_cover_two_alpha2
-- name    : Erdos617.cover_two_alpha2
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:25.431672+00:00
-- url     : https://prove2.me/theorems/f6bed74d-ec96-5fb7-ba82-1e473a0d5d53
-- title:
--   Two non-adjacent vertices dominate when alpha is at most 2
-- statement:
--   If $\alpha(S) \le 2$ and $b, c \in S \setminus A$ are non-adjacent, then $|A| \le \mathrm{dg}(b,A) + \mathrm{dg}(c,A)$.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Pairs.lean#L116-L151

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.cover_two_alpha2 {S A : Finset V} {b c : V} (hAS : A ⊆ S) (hb : b ∈ S) (hc : c ∈ S)
    (hbA : b ∉ A) (hcA : c ∉ A) (hbc : b ≠ c) (nbc : ¬ G.Adj b c) (hα : AlphaLe G S 2) :
    A.card ≤ dg G b A + dg G c A := by sorry
