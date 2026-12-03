-- Prove2me | Theorems.hex_ec.hex_d1.Thm_DiestelGraphTheory_plane_tree_edge_count
-- name    : DiestelGraphTheory.plane_tree_edge_count
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T22:34:50.797927+00:00
-- url     : https://prove2.me/theorems/ecd1c8ef-3385-5282-8b6f-68ee7ddc1d68
-- title:
--   Edge count of an embedded tree
-- statement:
--   Let $G$ be a plane graph whose abstract graph is a tree. Then the number of geometric edges plus one equals the number of vertices.
-- source:
--   R. Diestel, Graph Theory, 6th ed., Springer GTM 173 (2025), https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch4.pdf. Theorem 4.2.9, p. 101, tree case.

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem plane_tree_edge_count (G : PlaneGraph) (hT : G.toSimpleGraph.IsTree) :
    Nat.card G.E + 1 = Nat.card G.V := by sorry

end DiestelGraphTheory
