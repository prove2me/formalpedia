-- Prove2me | Theorems.hex_f6.hex_f5.Thm_Golovanov2026ParallelSum_type_two_one_one
-- name    : Golovanov2026ParallelSum.type_two_one_one
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:45:29.651169+00:00
-- url     : https://prove2.me/theorems/f6f5b1b8-c370-56be-902b-eb30bda9e78b
-- title:
--   Section 3: inputs of Jordan types [4] and [2, 1, 1]
-- statement:
--   The 4 x 4 shift N and C = E_24 + E_41 have N^3 != 0 = N^4, C^2 = E_21, C^3 = 0, det(N + C) = -1, the given inverse, and Par(N, C) = E_24.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Section 3, example after Theorem 3.1

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem type_two_one_one :
    let N : Matrix (Fin 4) (Fin 4) ℚ := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]
    let C : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 1, 0, 0, 0]
    N ^ 4 = 0 ∧ N ^ 3 ≠ 0 ∧ C ^ 2 = E 1 0 ∧ C ^ 3 = 0 ∧ (N + C).det = -1 ∧
      (N + C)⁻¹ = !![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, -1, 0; 0, 0, 1, 0] ∧ parallelSum N C = E 1 3 := by sorry

end Golovanov2026ParallelSum
