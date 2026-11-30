-- Prove2me | solution 1 for JacSign.W_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T09:15:11.121259+00:00
-- url     : https://prove2.me/submissions/9981a931-6e41-452b-8eff-1ab9f7c6f5b1

-- Sol generated from Tropical/JacobiSignedWeilFloorBound.lean
import Mathlib
import Definitions.hex_f3.hex_77.Def_Tropical_JacobiSignedWeilFloorBound
import Definitions.hex_ad.hex_57.Def_Tropical_JacobiSignedWeilFloorCore
import Theorems.hex_88.hex_76.Thm_JacSign_A_one_sq_le
import Theorems.hex_2b.hex_b7.Thm_JacSign_W_eq_A_one
import Theorems.hex_a8.hex_f0.Thm_JacSign_W_eq_zero_of_three_mod_four

/-!
# The Weil floor for the Jacobi-signed circle count

This file proves, completely elementarily (no algebraic geometry, no Hasse bound
imported), the **Weil bound**

`W p ^ 2 ≤ 4 * p`

for the Jacobi-signed circle count `W p = ∑_x χ(x(1-x²))` of
`JacobiSignedWeilFloorCore.lean`.  Equivalently `|W p| ≤ 2 √p`: the JACSIGN
statistic sits exactly at the square-root noise floor of a character sum.

The proof is a second-moment (averaging over quadratic twists) argument:

* `JacSign.chiSum_quadratic` : `∑_d χ((d-a)(d-b)) = p-1` if `a = b` and `-1` otherwise;
* `JacSign.A p d = ∑_x χ(x³ - d x)` is the trace of Frobenius of `y² = x³ - d x`;
* `JacSign.A_sq_scale` : `A p (c²) = χ(c) · A p 1` — all *square* twists carry the
  same squared trace;
* `JacSign.moment` : `∑_d (A p d)² = 2 p (p-1)` — the exact second moment;
* since squaring is at most `2`-to-`1`, the `p-1` scalings contribute
  `(p-1) · (A p 1)² ≤ 2 · 2p(p-1)`, whence `(A p 1)² ≤ 4p`.
-/

open Finset

open JacSign

variable (p : ℕ) [Fact p.Prime]














open JacSign in
theorem solution(hp : p ≠ 2) : (W p) ^ 2 ≤ 4 * (p : ℤ) := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  by_cases h3 : p % 4 = 3
  · rw [W_eq_zero_of_three_mod_four p h3]
    have hnn : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
    nlinarith
  · have h1 : p % 4 = 1 := by omega
    rw [W_eq_A_one p h1]
    exact A_one_sq_le p hp h1
