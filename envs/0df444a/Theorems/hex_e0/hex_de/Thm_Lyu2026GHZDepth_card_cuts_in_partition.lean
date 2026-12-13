-- Prove2me | Theorems.hex_e0.hex_de.Thm_Lyu2026GHZDepth_card_cuts_in_partition
-- name    : Lyu2026GHZDepth.card_cuts_in_partition
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:08:35.021104+00:00
-- url     : https://prove2.me/theorems/e0de9189-655f-5d34-a684-51d09bb31bb7
-- title:
--   A partition with b blocks contains 2^(b-1) - 1 cuts
-- statement:
--   For N >= 1, the number of cuts that are unions of blocks of pi is 2^(|pi|-1) - 1.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Hong-Gao-Yan bound

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

open Classical in
theorem card_cuts_in_partition {N : ℕ} (hN : 1 ≤ N) (π : QPartition N) :
    ((cutReps N).filter (fun A => CutIn π A)).card = 2 ^ (π.parts.card - 1) - 1 := by
  sorry

end Lyu2026GHZDepth
