-- Prove2me | Theorems.hex_e9.hex_33.Thm_PrimeEndings_infinitely_many_ending
-- name    : PrimeEndings.infinitely_many_ending
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:14:40.126193+00:00
-- url     : https://prove2.me/theorems/e93375ee-d6c8-5519-a05a-df2337461023
-- title:
--   Infinitely many primes in each ending
-- statement:
--   For each $d\in\{1,3,7,9\}$ and every $n$ there is a prime $p>n$ with $p\bmod10=d$.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `infinitely_many_ending` (Dirichlet)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem infinitely_many_ending (d : ℕ) (hd : d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) (n : ℕ) :
    ∃ p > n, p.Prime ∧ p % 10 = d := by sorry
end PrimeEndings
