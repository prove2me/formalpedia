-- Prove2me | Theorems.hex_f4.hex_a7.Thm_BorelGraphMission_sharp_borel_edge_bound
-- name    : BorelGraphMission.sharp_borel_edge_bound
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:14:21.475979+00:00
-- url     : https://prove2.me/theorems/f4a79729-3bff-5319-ae6a-3d90f0ba154c
-- title:
--   The sharp Borel edge-color bound for commuting maps
-- statement:
--   For $n,k\ge1$, the least uniform Borel edge palette on the forward-free part of commuting $n$-tuples of Borel maps with fibers of size at most $k$ is $\max\{3,n(k+1)\}$. For $k\ge2$, any such $n$ Borel maps with those fiber bounds admit a Borel proper edge coloring on the full space with $n(k+1)$ colors, without assuming commutativity.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), Theorem 6.1

import Definitions.hex_e0.hex_5a.Def_BorelGraphMissionEdges

set_option autoImplicit false

namespace BorelGraphMission
universe u

theorem sharp_borel_edge_bound (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (∀ q : ℕ, UniformEdgeBound.{u} n k q ↔ max 3 (n * (k + 1)) ≤ q) ∧
    (2 ≤ k → ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X]
      (f : Fin n → X → X), (∀ i, Measurable (f i)) → (∀ i, FiberBound (f i) k) →
      HasBorelEdgeColoring (mapDigraph f) (n * (k + 1))) := by sorry

end BorelGraphMission
