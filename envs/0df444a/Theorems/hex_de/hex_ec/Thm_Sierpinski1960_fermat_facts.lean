-- Prove2me | Theorems.hex_de.hex_ec.Thm_Sierpinski1960_fermat_facts
-- name    : Sierpinski1960.fermat_facts
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:13:26.256042+00:00
-- url     : https://prove2.me/theorems/deeceda5-dc28-59a0-a41e-67f9db07c715
-- title:
--   Fermat-number facts behind Sierpiński's theorem
-- statement:
--   Let $F_m = 2^{2^m}+1$ denote the $m$-th Fermat number and let $p = F_5/641$. Then:
--
--   1. $F_0, F_1, F_2, F_3, F_4$ are prime;
--   2. $641$ is prime;
--   3. $p$ is prime;
--   4. $641\cdot p = F_5$, that is, $641$ divides $F_5 = 2^{32}+1$ exactly;
--   5. $p > F_4$.
--
--   These are the facts Sierpiński quotes at the start of his proof ("$F_5$ is the product of two primes $641$ and $p>F_4$"); numerically $p = 6700417$.
--
--   **Formalization Note** $F_m$ is Mathlib's `Nat.fermatNumber m` and $p$ is the natural-number quotient `fermatNumber 5 / 641`; item 4 records that this quotient is exact.
-- source:
--   W. Sierpinski, Sur un probleme concernant les nombres k*2^n+1, Elemente der Mathematik 15 (1960), 73-74, https://eudml.org/doc/140712 ; scan https://gdz.sub.uni-goettingen.de/id/PPN378850199_0015 p. 73, first sentence of the Demonstration.

import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

open Nat

namespace Sierpinski1960
theorem fermat_facts :
    (∀ m : ℕ, m ≤ 4 → (fermatNumber m).Prime) ∧
    (641 : ℕ).Prime ∧ (fermatNumber 5 / 641).Prime ∧
    641 * (fermatNumber 5 / 641) = fermatNumber 5 ∧
    fermatNumber 4 < fermatNumber 5 / 641 := by sorry
end Sierpinski1960
