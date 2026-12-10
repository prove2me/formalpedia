-- Prove2me | Theorems.hex_e5.hex_c5.Thm_OneTwoThree_Weighting_even_blue_case
-- name    : OneTwoThree.Weighting.even_blue_case
-- status  : Proved
-- author  : @OvermanOu
-- created : 2026-12-10T02:43:17.87272+00:00
-- url     : https://prove2.me/theorems/e5c51b9a-08a5-5344-82c8-b7d2be3fef8c
-- title:
--   Section 3 (p. 13) — even-$|B|$ reduction after removing an edge $\{x, y\}$
-- statement:
--   Let $G = (V, E)$ be a finite graph with an edge $\{x, y\} \in E$ satisfying $\deg(x) \ge 3$ and $\deg(y) \ge 2$. Suppose $(R, B)$ is a good $R$-$B$-partition of $G[V \setminus \{x, y\}]$ (so $|B|$ is even) such that $N(x) \cap B \neq \emptyset$. Then $G$ admits a vertex-coloring edge-weighting $\omega : E \to \{1, 2, 3\}$.
-- source:
--   Ralph Keusch, A Solution to the 1-2-3 Conjecture, arXiv:2303.02611, Section 3 (Proof of Theorem 1, Case 1: $|B|$ even), p. 13

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting

namespace OneTwoThree.Weighting

open Finset SimpleGraph

theorem even_blue_case {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    (hx : 3 ≤ G.degree x) (hy : 2 ≤ G.degree y)
    (R B : Finset V) (hRB : IsGoodPartition G {x, y}ᶜ R B)
    (hzx : (G.neighborFinset x ∩ B).Nonempty) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by sorry

end OneTwoThree.Weighting
