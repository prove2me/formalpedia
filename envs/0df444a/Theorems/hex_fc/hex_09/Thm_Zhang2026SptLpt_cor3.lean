-- Prove2me | Theorems.hex_fc.hex_09.Thm_Zhang2026SptLpt_cor3
-- name    : Zhang2026SptLpt.cor3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:00.460057+00:00
-- url     : https://prove2.me/theorems/fc094294-f8f6-5756-95b6-8204daf460b1
-- title:
--   Corollary 3: PoA_F = S/s_1 when h = 1
-- statement:
--   For m >= 2 nondecreasing positive speeds and one SPT machine, the total-completion-time PoA equals S/s_1.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 6.2, Corollary 3

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem cor3 (m : ℕ) (s : Fin m → ℝ) (hm : 2 ≤ m) (hs : ∀ i, 0 < s i) (hmono : Monotone s) :
    PoAFEq s 1 ((∑ i, s i) / s ⟨0, by omega⟩) := by
  sorry

end Zhang2026SptLpt
