-- Prove2me | Theorems.hex_ef.hex_05.Thm_syracuse_valuation_windows_distinct_under_height_bound
-- name    : syracuse_valuation_windows_distinct_under_height_bound
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:11:52.441547+00:00
-- url     : https://prove2.me/theorems/ef057f92-deff-571b-b31e-8db25c03e6af
-- title:
--   Distinct valuation windows in an injective Syracuse prefix
-- statement:
--   Let $y$ be odd and let $m,k$ be natural numbers. Assume $y,T(y),\ldots,T^m(y)$ are pairwise distinct and
--   $$
--   3^m(y+1)\le 2^{m+k}.
--   $$
--   Then the length-$k$ sequences of two-adic valuations beginning at those $m+1$ orbit points are pairwise distinct. The valuation at a state $x$ is the exponent of two in $3x+1$.
-- source:
--   Derived from the proved valuation-prefix congruence https://prove2.me/theorems/97b3505f-d519-4267-91cc-4b5834a4c5be. The underlying parity encoding is described by Bernstein and Lagarias, The 3x+1 Conjugacy Map, Canadian Journal of Mathematics 48 (1996), pp. 1154–1156, https://doi.org/10.4153/CJM-1996-060-x.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate

theorem syracuse_valuation_windows_distinct_under_height_bound (y m k : ℕ) (hy : Odd y)
    (hsize : 3 ^ m * (y + 1) ≤ 2 ^ (m + k))
    (hinj : Set.InjOn (fun i : ℕ => syracuseStep^[i] y) {i | i ≤ m}) :
    Set.InjOn (fun i : ℕ => fun j : Fin k =>
      (3 * syracuseStep^[i + j.val] y + 1).factorization 2) {i | i ≤ m} := by sorry
