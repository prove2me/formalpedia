-- Prove2me | Theorems.hex_e4.hex_b8.Thm_ManjiJung2026RS_count_L_neg_one
-- name    : ManjiJung2026RS.count_L_neg_one
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:37.89332+00:00
-- url     : https://prove2.me/theorems/e4b8c2e8-ba85-5093-8479-44a0d19919ad
-- title:
--   Theorem 1: K - 1 + [q in Z] roots in (L, -1)
-- statement:
--   For n >= 2, the number of roots of P_n in (L, -1) is K - 1 + [q ∈ Z], K = ceil(q) - 1.
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Theorem 1, interval (L, -1)

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem count_L_neg_one (n : ℕ) (hn : 2 ≤ n) :
    (rootsIn (P n) (Set.Ioo L (-1)) : ℤ) = K n - 1 + qInt n := by
  sorry

end ManjiJung2026RS
