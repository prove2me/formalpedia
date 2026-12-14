-- Prove2me | Theorems.hex_ef.hex_06.Thm_PrimeEndings_square_not_prime
-- name    : PrimeEndings.square_not_prime
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T06:05:13.278606+00:00
-- url     : https://prove2.me/theorems/ef06fa47-0d7c-5392-a625-78639b31abc9
-- title:
--   The square of a prime is not prime
-- statement:
--   For every prime $p$, the number $p\cdot p$ is not prime. This is the reason the sieve must use every prime $p$ from $p^2$ on.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `square_not_prime`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem square_not_prime (p : ℕ) (hp : p.Prime) : ¬ (p * p).Prime := by sorry
end PrimeEndings
