-- Prove2me | Theorems.hex_ff.hex_1f.Thm_AfifurrahmanWicaksono2026_M_small
-- name    : AfifurrahmanWicaksono2026.M_small
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:19:09.178655+00:00
-- url     : https://prove2.me/theorems/ff1fbe41-c0c4-5e47-83ee-2d1663287d29
-- title:
--   M(K, H) for small K
-- statement:
--   If K^2 < H then M(K, H) = sum_{1 <= k <= K} tau(k^2), tau the divisor-counting function.
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Section 1

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem M_small (K H : ℕ) (h : K ^ 2 < H) :
    M K H = ∑ k ∈ Finset.Icc 1 K, (k ^ 2).divisors.card := by
  sorry

end AfifurrahmanWicaksono2026
