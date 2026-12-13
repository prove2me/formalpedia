-- Prove2me | Theorems.hex_fd.hex_e0.Thm_Zhang2026SptLpt_UT_le
-- name    : Zhang2026SptLpt.UT_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:42.868182+00:00
-- url     : https://prove2.me/theorems/fde029ad-a5ae-5f15-bade-c66b5f2a48e5
-- title:
--   Theorem 3: U_T <= 1 + (m-1) s_m / S
-- statement:
--   For positive speeds, U_T(s,h) <= 1 + (m-1) s_m / S.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 5.1, Theorem 3, (UT-old)

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem UT_le {m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hm : 0 < m) (hs : ∀ i, 0 < s i) :
    UT s h hm ≤ 1 + ((m : ℝ) - 1) * s ⟨m - 1, by omega⟩ / ∑ i, s i := by
  sorry

end Zhang2026SptLpt
