-- Prove2me | Theorems.hex_db.hex_c6.Thm_Lyu2026GHZDepth_Ystar_le_covVal
-- name    : Lyu2026GHZDepth.Ystar_le_covVal
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:07:07.028004+00:00
-- url     : https://prove2.me/theorems/dbc653fb-db85-500d-a9b2-abb132719dfe
-- title:
--   Y* is at most the value of any covering
-- statement:
--   For a k-covering y, Y*(N,k) <= sum_A y_A.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Eq. (2)

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem Ystar_le_covVal {N k : ℕ} {y : Finset (Fin N) → ℝ} (hy : IsCovering N k y) :
    Ystar N k ≤ covVal N y := by
  sorry

end Lyu2026GHZDepth
