-- Prove2me | Theorems.hex_5a.hex_32.Thm_BorelGraphMission_weilacher_integerAction_edgeColoring
-- name    : BorelGraphMission.weilacher_integerAction_edgeColoring
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:17:38.325023+00:00
-- url     : https://prove2.me/theorems/5a32de25-1869-580d-977a-af2434692258
-- title:
--   Borel $2n$-edge-coloring for the standard free integer action graph
-- statement:
--   For $n\ge2$, the standard-generator simple Schreier graph of any free Borel action of $\mathbb Z^n$ admits a proper Borel edge coloring with $2n$ colors.
-- source:
--   Felix Weilacher, Borel edge colorings for finite-dimensional groups, Theorem 2(3), §4.2.2 Lemma 8, https://arxiv.org/abs/2104.14646

import Definitions.hex_e0.hex_5a.Def_BorelGraphMissionEdges

set_option autoImplicit false

namespace BorelGraphMission
universe u v

theorem weilacher_integerAction_edgeColoring {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (n : ℕ) (hn : 2 ≤ n) (A : FreeBorelIntegerAction n X) :
    HasBorelEdgeColoring (mapDigraph (fun i : Fin n => A.act (integerBasisVector i))) (2 * n) := by sorry

end BorelGraphMission
