-- Prove2me | Theorems.hex_dc.hex_9c.Thm_Erdos617_erdos617_six_of_brooks
-- name    : Erdos617.erdos617_six_of_brooks
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:28.934495+00:00
-- url     : https://prove2.me/theorems/dc9cb7f6-7997-5eab-a21d-7bbfdb13bf0a
-- title:
--   Erdős Problem 617 for six colours, assuming Brooks's theorem
-- statement:
--   Assuming the needed case of Brooks's theorem: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses some colour.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Main.lean#L125-L169

import Mathlib
import Definitions.hex_31.hex_57.Def_E617_Main

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617

theorem Erdos617.erdos617_six_of_brooks (hB : BrooksSix) (χ : Sym2 (Fin 37) → Fin 6) :
    ∃ S : Finset (Fin 37), S.card = 7 ∧ ∃ c : Fin 6, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c := by sorry
