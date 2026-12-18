-- Prove2me | Theorems.hex_e4.hex_4e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_isTriangleCover_E_res
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.isTriangleCover_E_res
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:13.631049+00:00
-- url     : https://prove2.me/theorems/e44eddc6-36b8-5bff-b8d5-6d5d58eb011d
-- title:
--   The residual edge set E_res is a triangle cover of G
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, blue edges $E_{\mathrm{blue}}(P) = E(P) \cap E(O)$, repeated-source bases $B_h = \mathrm{repeatedBases}(\mathrm{lt})$, and greedy group centers $Y = \mathrm{groupCenters}(\mathrm{lt})$. Define the residual edge set $E_{\mathrm{res}}(\mathrm{lt}) = E(A) \cup E_{\mathrm{blue}}(P) \cup B_h \cup Y$. Then
--
--   $$
--   \mathrm{IsTriangleCover}\bigl(G,\, E_{\mathrm{res}}(\mathrm{lt})\bigr).
--   $$
--
--   Together with the cardinality bound on $E_{\mathrm{res}}(\mathrm{lt})$, this establishes the first inequality of Proposition B.3 (`residual_cover`).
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
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.isTriangleCover_E_res {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : IsTriangleCover G (E_res lt) := by sorry
