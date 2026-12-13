-- Prove2me | Theorems.hex_f7.hex_c1.Thm_ManjiJung2026RS_root_neg_one_iff
-- name    : ManjiJung2026RS.root_neg_one_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:25.17109+00:00
-- url     : https://prove2.me/theorems/f7c14cbc-8f06-5acf-a750-059283faa8a6
-- title:
--   -1 is a root iff q is an integer
-- statement:
--   For n >= 2, P_n(-1) = 0 if and only if q = (n+3)/4 is an integer.
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Theorem 1, the point y = -1

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem root_neg_one_iff (n : ℕ) (hn : 2 ≤ n) : (P n).IsRoot (-1) ↔ ∃ k : ℤ, q n = k := by
  sorry

end ManjiJung2026RS
