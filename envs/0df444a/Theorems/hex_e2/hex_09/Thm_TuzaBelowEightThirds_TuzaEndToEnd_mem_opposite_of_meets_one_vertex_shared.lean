-- Prove2me | Theorems.hex_e2.hex_09.Thm_TuzaBelowEightThirds_TuzaEndToEnd_mem_opposite_of_meets_one_vertex_shared
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.mem_opposite_of_meets_one_vertex_shared
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:55:00.367489+00:00
-- url     : https://prove2.me/theorems/e209a204-6cf3-5876-ae2c-5012776c99b1
-- title:
--   Opposite-edge forcing for a triangle meeting two single-vertex-sharing triangles
-- statement:
--   Let $V$ be a vertex set and let $v, c, x, d, z \in V$ be five pairwise distinct vertices defining two triangles $T_1 = \{v, c, x\}$ and $T_4 = \{v, d, z\}$ that share only the vertex $v$. For any 3-element subset $T \subseteq V$ whose edge set $E(T)$ intersects both $E(T_1)$ and $E(T_4)$ while containing neither $vc$ nor $vd$,
--
--   $$
--   xz \in E(T).
--   $$
--
--   This geometric lemma handles the Case 3 pair $\{T_1, T_4\}$ in the four-face domain analysis of the regional cover bound, ensuring that any triangle meeting both terminal faces while avoiding both spines must contain the extra opposite edge $xz$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A (TuzaAppendixA.lean)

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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.mem_opposite_of_meets_one_vertex_shared {T T₁ T₄ : Finset V} {v c x d z : V}
    (hT : T.card = 3) (hT₁ : T₁ = {v, c, x}) (hT₄ : T₄ = {v, d, z})
    (hvc : v ≠ c) (hvx : v ≠ x) (hcx : c ≠ x)
    (hvd : v ≠ d) (hvz : v ≠ z) (hdz : d ≠ z)
    (hcd : c ≠ d) (hcz : c ≠ z) (hxd : x ≠ d) (hxz : x ≠ z)
    (h1 : ¬ Disjoint (triEdges T) (triEdges T₁))
    (h4 : ¬ Disjoint (triEdges T) (triEdges T₄))
    (hno_vc : s(v, c) ∉ triEdges T)
    (hno_vd : s(v, d) ∉ triEdges T) :
    s(x, z) ∈ triEdges T := by sorry
