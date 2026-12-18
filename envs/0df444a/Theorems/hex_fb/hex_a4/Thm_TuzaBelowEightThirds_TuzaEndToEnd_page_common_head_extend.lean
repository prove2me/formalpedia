-- Prove2me | Theorems.hex_fb.hex_a4.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_common_head_extend
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.page_common_head_extend
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:19.885158+00:00
-- url     : https://prove2.me/theorems/fba41b25-3910-5d01-ab3c-bf75b95a7feb
-- title:
--   Extending a fixed apex choice across a common-head constraint under zero apex loss
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, let $J$ be a triangle in $H = G - E(A)$ edge-disjoint from $E_{\mathrm{page}}(\mathrm{lt})$, and let $q_1 \ne q_2 \in \mathrm{pageAvailSources}(\mathrm{lt})$ meet $J$ with orientation witnesses $d_1, d_2$ sharing a common head $d_1.z = d_2.z$. Assume $q_2$ loses no candidate apex to $J$ ($X_{q_2}^0 \setminus J = X_{q_2}^0$). Then for every preselected apex $y_1 \in X_{q_1}^0 \setminus J$, there exists a collision-free extension $y_2$:
--
--   $$
--   \exists\, y_2 \in X_{q_2}^0 \setminus J,\quad E\bigl(\mathrm{freePageOf}(O, q_1, y_1)\bigr) \cap E\bigl(\mathrm{freePageOf}(O, q_2, y_2)\bigr) = \emptyset.
--   $$
--
--   This extension lemma completes the transitive-tournament 3-source case of `isTriangleCover_E_page`, where a common-tail constraint is satisfied first and then extended across a coupled common-head constraint.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.page_common_head_extend {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J q₁ q₂ : Finset V}
    (hTH : lt.H.IsNClique 3 J) (hdisj : Disjoint (triEdges J) (E_page lt))
    (hq1A : q₁ ∈ pageAvailSources lt) (hq2A : q₂ ∈ pageAvailSources lt) (hne : q₁ ≠ q₂)
    (d₁ : GateData lt J q₁) (d₂ : GateData lt J q₂) (hhead : d₁.z = d₂.z)
    (hno_loss2 : candApices lt q₂ \ J = candApices lt q₂)
    {y₁ : V} (hy1 : y₁ ∈ candApices lt q₁ \ J) :
    ∃ y₂ ∈ candApices lt q₂ \ J,
      Disjoint (triEdges (freePageOf lt.O q₁ y₁)) (triEdges (freePageOf lt.O q₂ y₂)) := by sorry
