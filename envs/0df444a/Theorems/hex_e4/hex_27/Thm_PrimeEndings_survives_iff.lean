-- Prove2me | Theorems.hex_e4.hex_27.Thm_PrimeEndings_survives_iff
-- name    : PrimeEndings.survives_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:17:08.376542+00:00
-- url     : https://prove2.me/theorems/e427c3b4-8281-5f34-a243-a2134d3e24c1
-- title:
--   The sieve on the 40% keeps exactly the primes above 5
-- statement:
--   A number survives the sieve on the residues prime to ten exactly when it is a prime above $5$: $\texttt{Survives}\,n\iff n\text{ prime}\wedge 5<n$.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `survives_iff`, the main correctness theorem

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem survives_iff (n : ℕ) : Survives n ↔ n.Prime ∧ 5 < n := by sorry
end PrimeEndings
