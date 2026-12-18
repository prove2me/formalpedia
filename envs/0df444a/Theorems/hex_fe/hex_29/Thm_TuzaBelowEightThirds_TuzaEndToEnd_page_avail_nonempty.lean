-- Prove2me | Theorems.hex_fe.hex_29.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_avail_nonempty
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.page_avail_nonempty
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:55:43.605344+00:00
-- url     : https://prove2.me/theorems/fe29b19a-c051-5a84-94b2-251b1aad67e6
-- title:
--   Every available source meeting a triangle avoiding E_page retains a valid J-avoiding candidate apex
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, let $J$ be a triangle in $G$ edge-disjoint from $E_{\mathrm{page}}(\mathrm{lt})$, and let $q \in \mathrm{pageAvailSources}(\mathrm{lt})$ meet $J$ with gate orientation witness $d : \mathrm{GateData}(\mathrm{lt}, J, q)$. Writing $X_q^0 = \mathrm{candApices}(\mathrm{lt}, q)$ for the fixed candidate apex subset of $q$ (size $1$ on $Q_L$, size $2$ on $Q_{\ge 2}$), we have
--
--   $$
--   (X_q^0 \setminus J) \ne \emptyset \;\wedge\; \forall\, y \in X_q^0 \setminus J,\; \bigl(y \in X(q) \;\wedge\; E(\mathrm{freePageOf}(O, q, y)) \cap E(J) = \emptyset\bigr).
--   $$
--
--   This ensures that every incident source in $Q_J$ has at least one candidate replacement free page that avoids $J$.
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
import Definitions.hex_93.hex_80.Def_TuzaBelowEightThirds_TuzaAppendixB_part5

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.page_avail_nonempty {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J q : Finset V}
    (hJG : G.IsNClique 3 J) (hdisj : Disjoint (triEdges J) (E_page lt))
    (hqA : q ∈ pageAvailSources lt) (d : GateData lt J q) :
    (candApices lt q \ J).Nonempty ∧
    ∀ y ∈ candApices lt q \ J,
      y ∈ freeApices lt q ∧ Disjoint (triEdges (freePageOf lt.O q y)) (triEdges J) := by sorry
