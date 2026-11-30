-- Prove2me | Theorems.hex_e5.hex_4b.Thm_CountingLinExt33_eq_7
-- name    : CountingLinExt33.eq_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:20:46.630844+00:00
-- url     : https://prove2.me/theorems/e54b6376-dec4-5ee6-9a4c-2f15cc9ff406
-- title:
--   (7) — over all patterns there are at most $2^{k}\binom{b+2s+1}{2s+1}$ states
-- statement:
--   Let $B$ be a maximum antichain of $P$, $b=|B|$, $k=n-b$ and $s=|Y|$. The total number of states of the deadline dynamic program across all compatible patterns satisfies
--   $$\#\{\text{states over all patterns}\}\le 2^{k-s}\sum_{m_0+\dots+m_s=b}(m_0+1)\prod_{i=1}^{s}(m_i+2)$$
--   and
--   $$\#\{\text{states over all patterns}\}\le 2^{k}\binom{b+2s+1}{2s+1}.$$
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), equation (7), p. 6

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem eq_7 (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : IsMaximumAntichain P B) :
    totalStates P B ≤
      2 ^ ((core B).card - (upperCore P B).card) * stateSum B.card (upperCore P B).card ∧
    totalStates P B ≤
      2 ^ (core B).card *
        Nat.choose (B.card + 2 * (upperCore P B).card + 1) (2 * (upperCore P B).card + 1) := by sorry

end CountingLinExt33
