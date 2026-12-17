-- Prove2me | Theorems.hex_db.hex_81.Thm_MounirSy_MainSeparatedMinimal
-- name    : MounirSy.MainSeparatedMinimal
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:29:36.884647+00:00
-- url     : https://prove2.me/theorems/db8108c7-6de7-5461-8880-5e636608e0d7
-- title:
--   The minimal eventual recurrence for separated permutations
-- statement:
--   Count permutations of $2n+k$ integers with successive absolute differences greater than $n$. The tail starts at the nonnegative part of $k-3$. The operator $E$ shifts this sequence forward one step.
--
--   Fix $k\ge 2$ and let $a$ be the tail of the separated permutation counts. For every rational polynomial $P$ and every starting index $N$,
--   $$P(E)a(m)=0\ \text{for all }m\ge N\ \Longleftrightarrow\ \prod_{j=1}^{\lceil k/2\rceil}(X-j(k-j))\mid P.$$
--   The operator on the left is evaluated at index $m$. The product retains repeated roots.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/001-separated-permutations/SeparatedComplete.lean#L2472-L2474

import Definitions.hex_a4.hex_c9.Def_MounirSy_SeparatedMinimal

open Polynomial Separated

theorem MounirSy.MainSeparatedMinimal (k : ℕ) (hk : 2 ≤ k) (P : ℚ[X]) (N : ℕ) :
    (∀ m, N ≤ m → aeval E P (tailCount count k) m = 0) ↔ Pk k ∣ P := by sorry
