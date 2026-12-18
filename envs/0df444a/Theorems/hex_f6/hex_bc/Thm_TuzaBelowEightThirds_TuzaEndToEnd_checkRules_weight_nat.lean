-- Prove2me | Theorems.hex_f6.hex_bc.Thm_TuzaBelowEightThirds_TuzaEndToEnd_checkRules_weight_nat
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.checkRules_weight_nat
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:52:05.437082+00:00
-- url     : https://prove2.me/theorems/f6bc08a7-9a3b-507f-8c0a-75eed0e1d6e2
-- title:
--   Total Check-Triangle Rule Weight Bound
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, with $s$ single sources, $\lambda = |Q_L|$ singleton groups, $M_{24}$ groups of size $2$ or $\ge 4$, $M_3$ groups of size $3$, $b = |Q_L^{\mathrm{priv}}|$ private singleton sources, and $j = |H_L|$ distinct singleton hinges. Writing $\mathrm{count}(r)$ for the number of vertex two-colorings $c : V \to \{0, 1\}$ on which rule $r$ fires, the complete check-triangle rule list $\mathcal{R}_{\mathrm{check}}$ satisfies
--
--   $$
--   8 \sum_{r \in \mathcal{R}_{\mathrm{check}}} \mathrm{count}(r) + \bigl(10 M_{24} + 12 M_3 + 8\lambda\bigr)\,2^{|V|} \le \bigl(8s + b + 2j\bigr)\,2^{|V|}.
--   $$
--
--   Writing the total check-rule weight as $W_T$, this is the exact natural-number form of inequality (3.1) of Proposition 3.5, $W_T \le 8(s - \lambda) - 10 M_{24} - 12 M_3 + b + 2j$, avoiding subtraction underflow.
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
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.checkRules_weight_nat [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    8 * ((checkRules lt).map ruleCount).sum +
      (10 * (size24Groups lt).length + 12 * (size3Groups lt).length + 8 * (Q_L lt).card) *
        2 ^ Fintype.card V ≤
      (8 * (singleSources lt).card + (Q_L_priv lt).card + 2 * (H_L lt).card) *
        2 ^ Fintype.card V := by sorry
