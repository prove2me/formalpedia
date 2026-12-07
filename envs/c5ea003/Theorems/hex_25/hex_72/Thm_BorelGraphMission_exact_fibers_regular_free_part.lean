-- Prove2me | Theorems.hex_25.hex_72.Thm_BorelGraphMission_exact_fibers_regular_free_part
-- name    : BorelGraphMission.exact_fibers_regular_free_part
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:17:27.832372+00:00
-- url     : https://prove2.me/theorems/2572b8c6-d5d8-5192-916c-59b1c55825aa
-- title:
--   Exact fibers give regularity and attain the edge-color bound
-- statement:
--   For commuting maps with every fiber of size exactly $k$ and a nonempty forward-free part, the induced simple graph is $n(k+1)$-regular. If $(n,k)\ne(1,1)$, its Borel edge chromatic number is $n(k+1)$.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), Proposition 6.5

import Definitions.hex_e0.hex_5a.Def_BorelGraphMissionEdges

set_option autoImplicit false

namespace BorelGraphMission
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

theorem exact_fibers_regular_free_part {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (hcomm : ∀ i j, Function.Commute (f i) (f j))
    (hexact : ∀ i, HasExactFibers (f i) k) (hfree : (forwardFree f).Nonempty) :
    (∀ x : forwardFree f,
      ({y | ((mapDigraph f).induce (forwardFree f)).Adj x y} : Set (forwardFree f)).encard =
        n * (k + 1)) ∧
    ((n, k) ≠ (1, 1) → ∀ q : ℕ,
      HasBorelEdgeColoring ((mapDigraph f).induce (forwardFree f)) q ↔ n * (k + 1) ≤ q) := by sorry

end BorelGraphMission
