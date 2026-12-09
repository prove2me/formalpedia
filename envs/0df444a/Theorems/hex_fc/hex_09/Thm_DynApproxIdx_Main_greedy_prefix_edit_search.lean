-- Prove2me | Theorems.hex_fc.hex_09.Thm_DynApproxIdx_Main_greedy_prefix_edit_search
-- name    : DynApproxIdx.Main.greedy_prefix_edit_search
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:44:28.251785+00:00
-- url     : https://prove2.me/theorems/fc092104-a732-548e-918f-b0d0089090ea
-- title:
--   Greedy prefix edit search with three-way branching and explicit success multiplicity
-- statement:
--   After each longest common prefix, recursively try the three possible edits at a mismatch. For each dictionary string the number of successful searches is positive exactly when some prefix has published edit distance at most k from the pattern. There are at most 3^k successes and at most (3^(k+1)-1)/2 common-prefix calls, including for empty strings.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2 (per-identifier semantics and edit multiplicity). Cole, Gottlieb and Lewenstein, STOC 2004, Section 3.

import Definitions.hex_10.hex_fe.Def_DynApproxIdx_Main_GreedyPrefixEdits

namespace DynApproxIdx.Main
open DynApproxIdx.Main.GreedyPrefix PMEdits.Main

theorem greedy_prefix_edit_search (k : ℕ) (p s : List ℕ) :
    (0 < reports k p s ↔ ∃ t ≤ s.length, ed p (s.take t) ≤ k) ∧
    reports k p s ≤ 3^k ∧ 2*calls k p s + 1 ≤ 3^(k+1) := by sorry
end DynApproxIdx.Main
