-- Prove2me | Theorems.hex_ff.hex_31.Thm_Golovanov2026ParallelSum_regular_inputs_iff_kernel_two
-- name    : Golovanov2026ParallelSum.regular_inputs_iff_kernel_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:41:30.865471+00:00
-- url     : https://prove2.me/theorems/ff31472f-0389-5709-b0a7-ef1ccae88658
-- title:
--   Theorem 3.1: both inputs regular iff dim ker T = 2
-- statement:
--   Over an infinite field, in every realizing pair (N, C) of T, both N and C are regular nilpotent if and only if dim ker T = 2.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Theorem 3.1

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem regular_inputs_iff_kernel_two {F : Type*} [Field F] [Infinite F] (m : ℕ) (hm : 2 ≤ m)
    (T N C : Matrix (Fin m) (Fin m) F) (hN : IsNilpotent N) (hC : IsNilpotent C) (hS : IsUnit (N + C))
    (hT : T = parallelSum N C) :
    IsRegularNilpotent N ∧ IsRegularNilpotent C ↔ m - T.rank = 2 := by sorry

end Golovanov2026ParallelSum
