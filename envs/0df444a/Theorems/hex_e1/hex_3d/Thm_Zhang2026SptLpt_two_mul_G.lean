-- Prove2me | Theorems.hex_e1.hex_3d.Thm_Zhang2026SptLpt_two_mul_G
-- name    : Zhang2026SptLpt.two_mul_G
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:34.379565+00:00
-- url     : https://prove2.me/theorems/e13dbfe9-7a91-5ea1-98a8-c46e12dbea48
-- title:
--   Lemma 3 proof: closed form 2 r G_r(q) = q^2 + r q + b(r - b)
-- statement:
--   For r >= 1 and b = q mod r, 2 r G_r(q) = q^2 + r q + b (r - b) (equivalent to the paper's r G_r = r(a+1)q - a(a+1)r^2/2).
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 3, proof of Lemma 3

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem two_mul_G (r q : ℕ) (hr : 1 ≤ r) :
    2 * (r * G r q) = q * q + r * q + (q % r) * (r - q % r) := by
  sorry

end Zhang2026SptLpt
