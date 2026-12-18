-- Prove2me | Theorems.hex_ec.hex_c6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_singlePage_unique
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.singlePage_unique
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:25.398176+00:00
-- url     : https://prove2.me/theorems/ecc6c536-7822-599b-8eec-003057be7061
-- title:
--   Uniqueness of the free page of a single source
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $q \in \mathrm{singleSources}(\mathrm{lt})$ be a single source (so $|X(q)| = 1$). Then every free page $F$ of $q$ coincides with $\mathrm{singlePage}(\mathrm{lt}, q)$:
--
--   $$
--   \mathrm{IsFreePage}(\mathrm{lt}, q, F) \implies F = \mathrm{singlePage}(\mathrm{lt}, q).
--   $$
--
--   This ensures that covering the blue group center of $\mathrm{singlePage}(\mathrm{lt}, q)$ covers every free page of $q$ in the verification of the residual cover $E_{\mathrm{res}}$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix B (TuzaAppendixB.lean)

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.singlePage_unique {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q F : Finset V} (hq : q ∈ singleSources lt)
    (hF : IsFreePage lt q F) : F = singlePage lt q := by sorry
