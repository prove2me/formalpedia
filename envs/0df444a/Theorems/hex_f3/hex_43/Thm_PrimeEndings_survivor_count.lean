-- Prove2me | Theorems.hex_f3.hex_43.Thm_PrimeEndings_survivor_count
-- name    : PrimeEndings.survivor_count
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:14:51.72407+00:00
-- url     : https://prove2.me/theorems/f34345fa-7630-58bd-8e27-8fe0b31431d3
-- title:
--   Survivors count the primes
-- statement:
--   For every $x\ge5$: $\#\{n\le x:\texttt{Survives}\,n\}+3=\pi(x)$ (the $3$ counts $2,3,5$).
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `survivor_count`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem survivor_count (x : ℕ) (hx : 5 ≤ x) :
    ((Finset.range (x + 1)).filter Survives).card + 3 = Nat.primeCounting x := by sorry
end PrimeEndings
