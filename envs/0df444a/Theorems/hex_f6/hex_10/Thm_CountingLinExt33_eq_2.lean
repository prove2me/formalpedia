-- Prove2me | Theorems.hex_f6.hex_10.Thm_CountingLinExt33_eq_2
-- name    : CountingLinExt33.eq_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:17:41.201402+00:00
-- url     : https://prove2.me/theorems/f610ef6f-e9f7-54ea-88e4-b33c5e9752b8
-- title:
--   (2) — $|\mathcal I(P)|\le 2^{n}(3/4)^{k}$ with $k=n-\mathrm{width}(P)$
-- statement:
--   Let $P$ be a poset on $n$ elements, $b=\mathrm{width}(P)$ the maximum size of an antichain and $k=n-b$. Then
--   $$|\mathcal I(P)|\le 2^{n}\Bigl(\frac34\Bigr)^{k}.$$
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), equation (2), p. 3

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem eq_2 (n : ℕ) (P : PartialOrder (Fin n)) :
    (idealCount P Finset.univ : ℝ) ≤ 2 ^ n * (3 / 4 : ℝ) ^ (n - width P) := by sorry

end CountingLinExt33
