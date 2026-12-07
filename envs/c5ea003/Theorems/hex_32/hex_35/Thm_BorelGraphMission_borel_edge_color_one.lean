-- Prove2me | Theorems.hex_32.hex_35.Thm_BorelGraphMission_borel_edge_color_one
-- name    : BorelGraphMission.borel_edge_color_one
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:17:02.371791+00:00
-- url     : https://prove2.me/theorems/32353476-a388-5f6f-920b-0ffee4070367
-- title:
--   One bounded-to-one map has a $(k+1)$-edge-coloring
-- statement:
--   A Borel self-map with fibers of size at most $k\ge2$ generates a simple graph admitting a proper Borel edge coloring with $k+1$ colors on its full vertex space.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), Theorem 6.2

import Definitions.hex_e0.hex_5a.Def_BorelGraphMissionEdges

set_option autoImplicit false

namespace BorelGraphMission
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

theorem borel_edge_color_one (f : X → X) (hf : Measurable f) (k : ℕ)
    (hk : 2 ≤ k) (hbound : FiberBound f k) :
    HasBorelEdgeColoring (mapDigraph (fun _ : Fin 1 => f)) (k + 1) := by sorry

end BorelGraphMission
