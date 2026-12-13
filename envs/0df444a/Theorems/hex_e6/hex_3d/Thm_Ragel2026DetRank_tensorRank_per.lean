-- Prove2me | Theorems.hex_e6.hex_3d.Thm_Ragel2026DetRank_tensorRank_per
-- name    : Ragel2026DetRank.tensorRank_per
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:45.812937+00:00
-- url     : https://prove2.me/theorems/e63ddcc6-d4c5-5751-8b94-ff3135a2708e
-- title:
--   Theorem 3 (permanent): Trank over F_2 of per_n is 2^n - n
-- statement:
--   For every n >= 1 the tensor rank of the n x n permanent tensor over F_2 is exactly 2^n - n.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Theorem 3

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem tensorRank_per {n : ℕ} (hn : 1 ≤ n) : tensorRank (perTensor (ZMod 2) n) = 2 ^ n - n := by
  sorry

end Ragel2026DetRank
