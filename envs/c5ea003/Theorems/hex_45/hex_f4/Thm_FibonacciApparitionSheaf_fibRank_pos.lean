-- Prove2me | Theorems.hex_45.hex_f4.Thm_FibonacciApparitionSheaf_fibRank_pos
-- name    : FibonacciApparitionSheaf.fibRank_pos
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T10:32:26.320524+00:00
-- url     : https://prove2.me/theorems/45f46501-3022-429b-aa7a-55e0187cf475
-- title:
--   The rank of apparition is positive.
-- statement:
--   The rank of apparition is positive.
--
--   ```lean
--   theorem FibonacciApparitionSheaf.fibRank_pos{p : ℕ} (h : HasFibRank p) : 0 < fibRank p := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Algebra/PosetTheory/FibonacciApparitionSheaf.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Algebra/PosetTheory/FibonacciApparitionSheaf.lean#L93

-- Thm stub generated from Algebra/PosetTheory/FibonacciApparitionSheaf.lean
import Mathlib
import Definitions.hex_bb.hex_4b.Def_Algebra_PosetTheory_FibonacciApparitionSheaf

/-!
# The Fibonacci rank of apparition

For a modulus `p ≥ 1`, the *rank of apparition* (entry point) of `p` is the least positive
index `n` with `p ∣ F n`.  This file provides the general theory used by the Carmichael and
primitive-divisor developments:

* `exists_pos_dvd_fib` — every positive modulus divides some Fibonacci number of positive
  index.  The proof is the classical pigeonhole argument: the pair `(F n, F (n+1))` mod `p`
  takes finitely many values, and the Fibonacci recursion can be run backwards, so the
  initial pair `(0, 1)` recurs.
* `fibRank` — the rank of apparition, defined by `Nat.find` when it exists and `0`
  otherwise, so that it is a total function.
* `fibRank_pos`, `dvd_fib_fibRank`, `fibRank_min` — its defining properties.
* `fibRank_dvd_iff` — the *strong divisibility* characterisation `p ∣ F n ↔ fibRank p ∣ n`,
  a consequence of `Nat.fib_gcd`.
-/

open FibonacciApparitionSheaf

theorem FibonacciApparitionSheaf.fibRank_pos{p : ℕ} (h : HasFibRank p) : 0 < fibRank p := by sorry
