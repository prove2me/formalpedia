-- Prove2me | Theorems.hex_f9.hex_01.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_complement_paired_bound
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_complement_paired_bound
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:57:49.911756+00:00
-- url     : https://prove2.me/theorems/f901d476-396c-5fff-9d77-7d661bc93c3c
-- title:
--   Complementary-Switch Bound on Free Moving Edges Lying on Paired Roots
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, let $R_{\mathrm{rep}} \subseteq Q_L^{\mathrm{priv}}$, and let $w : T \to \{0, 1\}$ be any switch configuration on $T = Q_L^{\mathrm{priv}} \cup Q_L^{\mathrm{safe}}$. Then the number of free moving edges of $w$ lying on paired roots satisfies
--
--   $$
--   \bigl|E_{\mathrm{freeMov}}(w) \cap E\bigl(\mathrm{pairedRoots}(O, A)\bigr)\bigr| \le t - u + v + v_T^{\mathrm{ex}},
--   $$
--
--   where $t = 3|O| - \tau(G) - |A|$, $u$ is the number of paired roots touched by $Q$, $v = |R_{\mathrm{rep}} \cap \mathrm{links}|$, and $v_T^{\mathrm{ex}} = |(T \setminus R_{\mathrm{rep}}) \cap \mathrm{links}|$. This deterministic bound holds at every point $w$ of the switch cube and transfers the paired-root contribution into the quantity $V + v_T^{\mathrm{ex}}$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 5, Lemma 5.1 (TuzaSection56.lean)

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
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_complement_paired_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {R_rep : Finset (Finset V)}
    (hRep_sub : R_rep ⊆ Q_L_priv lt)
    (w : { q // q ∈ sec56_T lt } → Bool) :
    let v : ℤ := (R_rep ∩ links lt.O lt.A lt.Q).card
    let v_T_ex : ℤ := ((sec56_T lt \ R_rep) ∩ links lt.O lt.A lt.Q).card
    let u : ℤ := (touchedPairedRoots lt.O lt.A lt.Q).card
    let t : ℤ := 3 * (lt.O.card : ℤ) - tau G - lt.A.card
    (sec56_freeMovingEdges lt w ∩ packEdges (pairedRoots lt.O lt.A)).card ≤
      t - u + v + v_T_ex := by sorry
