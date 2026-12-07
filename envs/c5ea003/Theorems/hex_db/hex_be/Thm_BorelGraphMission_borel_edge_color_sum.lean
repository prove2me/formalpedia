-- Prove2me | Theorems.hex_db.hex_be.Thm_BorelGraphMission_borel_edge_color_sum
-- name    : BorelGraphMission.borel_edge_color_sum
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:17:10.908386+00:00
-- url     : https://prove2.me/theorems/dbbe972f-8d1e-5dcc-949f-c1f1d67140be
-- title:
--   The edge palette for heterogeneous fiber bounds
-- statement:
--   If the finitely many Borel maps have fiber bounds $k_i\ge2$, the full underlying graph admits a proper Borel edge coloring with $\sum_i(k_i+1)$ colors.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), Corollary 6.3

import Definitions.hex_e0.hex_5a.Def_BorelGraphMissionEdges

set_option autoImplicit false

namespace BorelGraphMission
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

theorem borel_edge_color_sum {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i) (hbound : ∀ i, FiberBound (f i) (k i)) :
    HasBorelEdgeColoring (mapDigraph f) (∑ i, (k i + 1)) := by sorry

end BorelGraphMission
