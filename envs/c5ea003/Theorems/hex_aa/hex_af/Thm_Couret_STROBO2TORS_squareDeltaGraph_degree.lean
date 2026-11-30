-- Prove2me | Theorems.hex_aa.hex_af.Thm_Couret_STROBO2TORS_squareDeltaGraph_degree
-- name    : Couret.STROBO2TORS.squareDeltaGraph_degree
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:18:42.993747+00:00
-- url     : https://prove2.me/theorems/aaafae77-4542-439b-867e-caf674f0174e
-- title:
--   Delta-graph degree splits into ordinary and nontranslation degrees
-- statement:
--   Let $G$ be a finite abelian group. Write $H=G[2]=\{u:2u=0\}$, $K=G[3]=\{v:3v=0\}$, $h=|H|$, $t=|K|$, $n=|G|$, and $q=|2G|$. For a triple support $S$, let $\mathcal F(S)$ be all three-element supports having the same ordered pair-sum counts, and $\mathcal O(S)=\{S+u:u\in H\}$. An ordinary fibre has size $h$; an exceptional fibre has size $2h$. For any fibre $F$, put $F^\circ=\{S\in F:0\notin S\}$. For every finite support $S$ and $k\in\mathbb N$, the graph of square-equivalent triples at symmetric-difference size $k$ satisfies
--
--   $$\deg_{{\rm square},k}(S)=\deg_{{\rm ord},k}(S)+\deg_{{\rm nt},k}(S).$$
--
--   This describes the finite triple-support square fibres.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/Strobo2TorsDeltaCount.lean, lines 90–114; source file SHA-256 ef09c8cbd39579c9c01a7881f4d218e3fdcbd5e90916131e3bd3e7c80a42eb7e; theorem Couret.STROBO2TORS.squareDeltaGraph_degree

import Aesop
import Definitions.hex_f2.hex_e1.Def_Couret_Strobo2TorsDeltaCount_79a5ff554435
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Theorems.hex_60.hex_24.Thm_Couret_STROBO2TORS_nontranslationDeltaGraph_adj_iff
import Definitions.hex_c4.hex_19.Def_Couret_Strobo2TorsDeltaTwoCount_96c8f007ba6a
import Definitions.hex_b4.hex_4c.Def_Couret_Strobo2TorsDeltaExceptionalCount_9f9783d90924
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

open scoped BigOperators symmDiff

/-!
Exact unordered pair counts at symmetric-difference sizes two, four and six.
The vertices are three-element subsets of a finite abelian group; zero is
permitted. The graph adjacency theorem identifies the counted objects with
the labelled ordered convolution square, including diagonal pairs.
The two branch graphs have disjoint neighbour sets, so their edge counts
add. Natural-number subtraction is used throughout, including small groups.
-/

namespace Couret.STROBO2TORS





variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem squareDeltaGraph_degree (S : Finset G) (k : ℕ) :
    (squareDeltaGraph (G := G) k).degree S =
      (ordinaryDeltaGraph (G := G) k).degree S +
        (nontranslationDeltaGraph (G := G) k).degree S := by sorry



























end Couret.STROBO2TORS
