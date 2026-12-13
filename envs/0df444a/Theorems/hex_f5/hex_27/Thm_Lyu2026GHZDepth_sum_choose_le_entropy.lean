-- Prove2me | Theorems.hex_f5.hex_27.Thm_Lyu2026GHZDepth_sum_choose_le_entropy
-- name    : Lyu2026GHZDepth.sum_choose_le_entropy
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:09:35.62494+00:00
-- url     : https://prove2.me/theorems/f527ab52-f241-50e0-84f8-60f45a6c2d70
-- title:
--   sum_{s<=g} C(N,s) <= 2^(N H(g/N)) for 2g <= N
-- statement:
--   For 2g <= N, sum_{s=0}^{g} C(N,s) <= 2^(N H(g/N)).
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Supplemental Material Sec. S2

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem sum_choose_le_entropy {N g : ℕ} (hg : 2 * g ≤ N) :
    (∑ s ∈ range (g + 1), (Nat.choose N s : ℝ)) ≤ (2 : ℝ) ^ ((N : ℝ) * binEntropy2 ((g : ℝ) / N)) := by
  sorry

end Lyu2026GHZDepth
