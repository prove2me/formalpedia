-- Prove2me | Theorems.hex_e4.hex_77.Thm_Nishibuchi2026_S_q_eq
-- name    : Nishibuchi2026.S_q_eq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:33:39.518673+00:00
-- url     : https://prove2.me/theorems/e477aa2d-f0db-5a1d-9413-4f7b19d03a78
-- title:
--   Lemma 3: for even m, S_{15m+1} = {3m+2, 3m+4, ..., 5m} and |S_{15m+1}| = m
-- statement:
--   For even m, the even integers t with q/5 < t < q/3 (q = 15m+1) are exactly 3m+2+2j for j < m, so there are m of them.
-- source:
--   Y. Nishibuchi, Infinitude of non-Wall-Sun-Sun primes, arXiv:2612.24870 (2026), Proof of Lemma 3

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset

theorem S_q_eq (m : ℕ) (hm : Even m) :
    S (15 * m + 1) = (range m).image (fun j => 3 * m + 2 + 2 * j) ∧
      (S (15 * m + 1)).card = m := by
  sorry

end Nishibuchi2026
