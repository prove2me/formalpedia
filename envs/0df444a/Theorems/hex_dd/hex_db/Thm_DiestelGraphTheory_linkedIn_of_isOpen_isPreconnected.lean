-- Prove2me | Theorems.hex_dd.hex_db.Thm_DiestelGraphTheory_linkedIn_of_isOpen_isPreconnected
-- name    : DiestelGraphTheory.linkedIn_of_isOpen_isPreconnected
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T22:52:39.209034+00:00
-- url     : https://prove2.me/theorems/dddbdf09-b29f-5445-a310-3ca01a24e40e
-- title:
--   An open connected planar set admits polygonal arcs between its points
-- statement:
--   Any two distinct points in an open preconnected subset of the Euclidean plane can be joined by a simple polygonal arc contained in that set. Equal points are linked by definition.
-- source:
--   R. Diestel, Graph Theory, 6th ed., Springer GTM 173 (2025), https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch4.pdf. Section 4.1, p. 94, the characterization of regions of open planar subsets via polygonal-arc linkage.

import Definitions.hex_ca.hex_0e.Def_DiestelGraphTheory_PolygonalArc

namespace DiestelGraphTheory

theorem linkedIn_of_isOpen_isPreconnected (O : Set (ℝ × ℝ))
    (hO : IsOpen O) (hC : IsPreconnected O) (a b : ℝ × ℝ) (ha : a ∈ O) (hb : b ∈ O) :
    LinkedIn O a b := by sorry

end DiestelGraphTheory
