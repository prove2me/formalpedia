-- Prove2me | Theorems.hex_e9.hex_f3.Thm_Pankov2026_weight_distance
-- name    : Pankov2026.weight_distance
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:29:00.482587+00:00
-- url     : https://prove2.me/theorems/e9f39afe-f337-57d1-bd1a-c83b8ebdefd2
-- title:
--   Weight-2m vectors at distance 2m have supports meeting in m points
-- statement:
--   If |I| = |J| = 2m then |I symmetric difference J| = 2m iff |I intersect J| = m.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Section 2

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem weight_distance (n m : ℕ) (I J : Finset (Fin n)) (hI : I.card = 2 * m)
    (hJ : J.card = 2 * m) : (symmDiff I J).card = 2 * m ↔ (I ∩ J).card = m := by
  sorry

end Pankov2026
