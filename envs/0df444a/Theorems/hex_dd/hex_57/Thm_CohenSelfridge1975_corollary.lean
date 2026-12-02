-- Prove2me | Theorems.hex_dd.hex_57.Thm_CohenSelfridge1975_corollary
-- name    : CohenSelfridge1975.corollary
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T12:42:38.512304+00:00
-- url     : https://prove2.me/theorems/dd571c0d-844e-56e2-a0e8-28fd9089df2d
-- title:
--   Cohen–Selfridge: $47867742232066880047611079$ is prime and avoids $2^n\pm p$
-- statement:
--   Let $N=47867742232066880047611079$. Then $N$ is prime, and for every $n\ge0$ and every prime $p$,
--   $$N\ne 2^n+p,\qquad N+2^n\ne p,\qquad N+p\ne 2^n .$$
--
--   Here $x$ is a **sum or difference of a power of two and a prime** if $x=2^n+p$, $x=p-2^n$ or $x=2^n-p$ for some $n\ge0$ and prime $p$; the last two are written $x+2^n=p$ and $x+p=2^n$.
--
--   This is the Corollary on p. 79 of Cohen and Selfridge (1975).
-- source:
--   F. Cohen, J. L. Selfridge, Not every number is the sum or difference of two prime powers, Math. Comp. 29 (1975), 79-81, DOI 10.1090/S0025-5718-1975-0376583-0, https://www.ams.org/journals/mcom/1975-29-129/S0025-5718-1975-0376583-0/ p. 79, Corollary.

import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Int.Basic

namespace CohenSelfridge1975
theorem corollary :
    Nat.Prime 47867742232066880047611079 ∧
      ∀ n p : ℕ, p.Prime →
        47867742232066880047611079 ≠ 2 ^ n + p ∧ 47867742232066880047611079 + 2 ^ n ≠ p ∧
          47867742232066880047611079 + p ≠ 2 ^ n := by sorry
end CohenSelfridge1975
