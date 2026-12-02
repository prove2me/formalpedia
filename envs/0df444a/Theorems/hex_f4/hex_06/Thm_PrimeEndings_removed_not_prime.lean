-- Prove2me | Theorems.hex_f4.hex_06.Thm_PrimeEndings_removed_not_prime
-- name    : PrimeEndings.removed_not_prime
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:13:56.119084+00:00
-- url     : https://prove2.me/theorems/f40607e5-4077-537e-97cc-2094ec5e2c6b
-- title:
--   Removed endings contain no prime
-- statement:
--   No $n>5$ with last digit $0,2,4,5,6$ or $8$ is prime.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `removed_not_prime`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem removed_not_prime (n : ℕ) (h5 : 5 < n)
    (hd : n % 10 = 0 ∨ n % 10 = 2 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 8) :
    ¬ n.Prime := by sorry
end PrimeEndings
