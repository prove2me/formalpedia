-- Prove2me | Theorems.hex_f5.hex_e8.Thm_Golovanov2026ParallelSum_nilpotent_output_index_bound
-- name    : Golovanov2026ParallelSum.nilpotent_output_index_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:40:42.078557+00:00
-- url     : https://prove2.me/theorems/f5e880ab-a28e-539b-91fb-ef843c87bc6d
-- title:
--   Proposition 2.2: a nilpotent residue has index at most m - 1
-- statement:
--   For complex m x m nilpotent N, C with N + C invertible, if nu = Par(N, C) is nilpotent then nu^(m-1) = 0.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Proposition 2.2

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem nilpotent_output_index_bound (m : ℕ) (hm : 2 ≤ m) (N C : Matrix (Fin m) (Fin m) ℂ) (hN : IsNilpotent N)
    (hC : IsNilpotent C) (hS : IsUnit (N + C)) (hν : IsNilpotent (parallelSum N C)) :
    parallelSum N C ^ (m - 1) = 0 := by sorry

end Golovanov2026ParallelSum
