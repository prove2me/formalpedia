-- Prove2me | Theorems.hex_b8.hex_8a.Thm_Couret_STROBO2TORS_nontranslationDeltaGraph_four_twice_edges_numeric
-- name    : Couret.STROBO2TORS.nontranslationDeltaGraph_four_twice_edges_numeric
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:25:56.096864+00:00
-- url     : https://prove2.me/theorems/b88a8f49-a061-43d3-970b-30590900fee3
-- title:
--   Distance-four nontranslation edge count
-- statement:
--   Let $G$ be a finite abelian group. Write $H=G[2]=\{x:2x=0\}$, $K=G[3]=\{x:3x=0\}$, $n=|G|$, $h=|H|$, and $t=|K|$. For a finite support $S$, let $Q_S(z)$ count ordered pairs in $S^2$ with sum $z$, let $F(S)$ be its fibre among three-element supports, and put $S+u=\{x+u:x\in S\}$. The nontranslation graph restricted to symmetric-difference size four satisfies $$2|E(\Gamma^{\mathrm{nt}}_4)|=n(h-1)(t-1).$$
--
--   This counts edges without orientations.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/Strobo2TorsDeltaExceptionalCount.lean, lines 295–300; source file SHA-256 f29a05e63c72c6391cb5af4eda72214b169f1bd248608234ab836d615b0d4ef0; theorem Couret.STROBO2TORS.nontranslationDeltaGraph_four_twice_edges_numeric

import Aesop
import Definitions.hex_b4.hex_4c.Def_Couret_Strobo2TorsDeltaExceptionalCount_9f9783d90924
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Theorems.hex_ea.hex_92.Thm_Couret_STROBO2TORS_exceptionalSupports_card
import Theorems.hex_2a.hex_94.Thm_Couret_STROBO2TORS_nontranslationDeltaGraph_degree_four
import Definitions.hex_2b.hex_f1.Def_Couret_Strobo2TorsCore_3589e2e5b464
import Definitions.hex_be.hex_7c.Def_Couret_Strobo2TorsNontranslationUnordered_7692bff20374

set_option autoImplicit false

/-!
Unordered nontranslation collisions, split by symmetric-difference size.
The ambient group is finite abelian, supports have cardinality three, and
zero is permitted. An exceptional source has one delta-four neighbour and
`|G[2]| - 1` delta-six neighbours. Graph degree sums count unordered pairs
twice, so the final statements require no division in natural numbers.
-/

open scoped BigOperators symmDiff

namespace Couret.STROBO2TORS

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem nontranslationDeltaGraph_four_twice_edges_numeric :
    2 * (nontranslationDeltaGraph (G := G) 4).edgeFinset.card =
      Fintype.card G * ((twoTorsion : Finset G).card - 1) *
        ((threeTorsion : Finset G).card - 1) := by sorry







end Couret.STROBO2TORS
