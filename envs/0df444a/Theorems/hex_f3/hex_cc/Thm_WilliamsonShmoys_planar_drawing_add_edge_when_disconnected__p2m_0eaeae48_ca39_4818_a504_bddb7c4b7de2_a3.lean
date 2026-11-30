-- Prove2me | Theorems.hex_f3.hex_cc.Thm_WilliamsonShmoys_planar_drawing_add_edge_when_disconnected__p2m_0eaeae48_ca39_4818_a504_bddb7c4b7de2_a3
-- name    : WilliamsonShmoys.planar_drawing_add_edge_when_disconnected__p2m_0eaeae48_ca39_4818_a504_bddb7c4b7de2_a3
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T08:10:33.359412+00:00
-- url     : https://prove2.me/theorems/f3cc24e6-d1b8-4aae-a4a3-597bfb5e0269
-- title:
--   Add a drawable edge to a disconnected drawing with at least three vertices
-- statement:
--   For a finite ordered vertex type with at least three vertices, any disconnected graph with the specified crossing-free drawing has a drawing-preserving supergraph on the same vertices with strictly more edges. The size hypothesis rules out the empty-vertex counterexample that disproved the earlier child. Isolated vertices are still allowed; connected graphs are outside this lemma’s premise. A proof route is to replace the finite embedded graph by a polygonal embedding preserving incidences, use the component-face incidence structure to find distinct components incident to a common face, and draw an arc through that face between vertices of those components. The resulting arc must avoid all other vertices and meet existing edge arcs only at its endpoints, as required by the definition. This is the remaining topological obligation.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false
open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_add_edge_when_disconnected__p2m_0eaeae48_ca39_4818_a504_bddb7c4b7de2_a3
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : HasPlanarDrawingOn G)
    (hCard : 3 ≤ Fintype.card V)
    (hDisc : ¬ G.Connected) :
    ∃ H : SimpleGraph V, G ≤ H ∧ HasPlanarDrawingOn H ∧ G.edgeSet ⊂ H.edgeSet := by sorry
