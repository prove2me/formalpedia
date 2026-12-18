-- Prove2me | Theorems.hex_f6.hex_bd.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ncOrPrivRuleFor_weight
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.ncOrPrivRuleFor_weight
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:36.07629+00:00
-- url     : https://prove2.me/theorems/f6bd7044-d800-5cb4-9155-3cc99656a430
-- title:
--   Exact Weight Bounds for Selected-Page Noncentral and Private Rules
-- statement:
--   Let $g$ be the $i$-th greedy page group of size $\delta = |g.\mathrm{sources}|$ in a lexicographically optimal three-packing $(O, A, P)$ of $G = (V, E)$, and let $q \in \mathrm{selectedSet}(g)$. Denoting by $\mathrm{count}(r)$ the number of vertex two-colorings $c : V \to \{0, 1\}$ on which rule $r$ fires, the noncentral-or-private rule $r = \mathrm{ncOrPrivRuleFor}(i, q)$ satisfies:
--
--   $$
--   8\,\mathrm{count}(r) \begin{cases}
--   = 3 \cdot 2^{|V|} & \text{if } q \text{ is private}, \\
--   = 4 \cdot 2^{|V|} & \text{if } q \text{ is nonprivate and } \delta \ge 4, \\
--   \le 2 \cdot 2^{|V|} & \text{if } q \text{ is nonprivate and } \delta = 2, \\
--   \le 3 \cdot 2^{|V|} & \text{if } q \text{ is nonprivate and } \delta = 3.
--   \end{cases}
--   $$
--
--   These per-page weight bounds feed directly into the group-level cost analysis of Proposition 3.5, while allowing the $\delta \ge 4$ noncentral crossing rule to also cover set-aside boundary triangles at no additional weight.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2, Proposition 3.5 (TuzaSection34.lean)

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.ncOrPrivRuleFor_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (idx : Fin (greedyGroups lt).length)
    (q : { q : Finset V // q ∈ selectedSet (greedyGroups lt)[idx.1] }) :
    let g := (greedyGroups lt)[idx.1]
    (IsPrivateSource lt q.1 →
      8 * ruleCount (ncOrPrivRuleFor lt idx q) = 3 * 2 ^ Fintype.card V) ∧
    (¬ IsPrivateSource lt q.1 → 4 ≤ g.sources.card →
      8 * ruleCount (ncOrPrivRuleFor lt idx q) = 4 * 2 ^ Fintype.card V) ∧
    (¬ IsPrivateSource lt q.1 → g.sources.card = 2 →
      8 * ruleCount (ncOrPrivRuleFor lt idx q) ≤ 2 * 2 ^ Fintype.card V) ∧
    (¬ IsPrivateSource lt q.1 → g.sources.card = 3 →
      8 * ruleCount (ncOrPrivRuleFor lt idx q) ≤ 3 * 2 ^ Fintype.card V) := by sorry
