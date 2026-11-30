-- Prove2me | Theorems.hex_e1.hex_ba.Thm_GraphIsoTesting_FixedGraph_gadgetOracle_valid
-- name    : GraphIsoTesting.FixedGraph.gadgetOracle_valid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:36:31.603732+00:00
-- url     : https://prove2.me/theorems/e1bad33a-4dbc-510c-98df-13816d4aa288
-- title:
--   The explicit port oracle of the parity graph $G_b$ is a valid incidence oracle
-- statement:
--   Let $A\in\mathbb F_2^{m\times k}$ have exactly three nonzero entries in every row and exactly six in every column, and let $b\in\mathbb F_2^m$. Let $G_b$ be the parity graph of Section 3.1 (variable anchors, value vertices, constraint anchors and the four fixed-label assignment vertices per row) and let $g_b$ be the explicit incidence oracle of Section 3.3 with 13 ports (ports $1,\dots,13$ represented by $0,\dots,12$).
--
--   Then $g_b$ is a valid incidence oracle for $G_b$ with degree bound $13$: for every vertex $v$ the ports returning a neighbor form an initial segment $\{0,\dots,r-1\}$ with $r\le 13$, the returned vertices are exactly the neighbors of $v$ in $G_b$, and no neighbor is returned at two different ports.
--
--   This is the precise sense in which the tester for $G_b$ in the reduction may be answered through $g_b$; in particular $G_b$ has maximum degree at most 13.
-- source:
--   Amit Dror, A Linear Lower Bound on Testing Graph Isomorphism in the Bounded-Degree Model, STOC 2027 submission #130, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/130.pdf, pp. 8-10, Section 3.1 (construction) and Section 3.3 (incidence oracle g_b, equations (4)-(5) and anchor ports)

import Mathlib
import Definitions.hex_53.hex_f6.Def_GraphIsoTesting_FixedGraph_ParityGadget

namespace GraphIsoTesting.FixedGraph

theorem gadgetOracle_valid {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A)
    (b : Fin m → Bit) :
    ValidOracle (gadgetGraph A h b) 13 (gadgetOracle A h b) := by sorry

end GraphIsoTesting.FixedGraph
