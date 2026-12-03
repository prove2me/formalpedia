-- Prove2me | Theorems.hex_f3.hex_7e.Thm_DiestelGraphTheory_plane_ordered_arcs
-- name    : DiestelGraphTheory.plane_ordered_arcs
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T23:11:34.611305+00:00
-- url     : https://prove2.me/theorems/f37e7d17-72df-5f74-800c-510e0f36bf3f
-- title:
--   A Diestel plane graph gives a crossing-free ordered arc drawing
-- statement:
--   A plane graph in Diestel’s sense gives a crossing-free arc drawing of its abstract graph, with one parametrization per edge oriented according to an ordering of the vertices.
-- source:
--   R. Diestel, Graph Theory, 6th ed. (2025), https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch4.pdf. Sections 4.2 and 4.4, passage from an embedded plane graph to a planar abstract graph.

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

namespace DiestelGraphTheory

theorem plane_ordered_arcs (G : PlaneGraph) [Fintype G.V] [LinearOrder G.V] :
    WilliamsonShmoys.HasPlanarDrawingOn G.toSimpleGraph := by sorry

end DiestelGraphTheory
