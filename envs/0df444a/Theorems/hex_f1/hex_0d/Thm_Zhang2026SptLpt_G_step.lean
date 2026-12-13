-- Prove2me | Theorems.hex_f1.hex_0d.Thm_Zhang2026SptLpt_G_step
-- name    : Zhang2026SptLpt.G_step
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:45.248111+00:00
-- url     : https://prove2.me/theorems/f10d1c37-f094-58a8-9590-51dcf828a158
-- title:
--   Lemma 3 proof: r q + b(r - b) is nondecreasing in r
-- statement:
--   For r >= 1, r q + (q mod r)(r - q mod r) <= (r+1) q + (q mod (r+1))(r + 1 - q mod (r+1)).
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 3, proof of Lemma 3

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem G_step (r q : ℕ) (hr : 1 ≤ r) :
    r * q + (q % r) * (r - q % r) ≤ (r + 1) * q + (q % (r + 1)) * (r + 1 - q % (r + 1)) := by
  sorry

end Zhang2026SptLpt
