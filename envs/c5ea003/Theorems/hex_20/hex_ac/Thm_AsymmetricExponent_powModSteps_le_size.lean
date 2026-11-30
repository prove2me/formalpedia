-- Prove2me | Theorems.hex_20.hex_ac.Thm_AsymmetricExponent_powModSteps_le_size
-- name    : AsymmetricExponent.powModSteps_le_size
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T02:32:43.776408+00:00
-- url     : https://prove2.me/theorems/20ac93b1-9e6e-4b39-b27e-f2ca3e4d675d
-- title:
--   Logarithmic recursion depth.
-- statement:
--   **Logarithmic recursion depth.**
--
--   ```lean
--   theorem AsymmetricExponent.powModSteps_le_size: ∀ n : ℕ, powModSteps n ≤ Nat.size n := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/AsymmetricExponent/PolyTime.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/AsymmetricExponent/PolyTime.lean#L63

-- Thm stub generated from Cryptography/AsymmetricExponent/PolyTime.lean
import Mathlib
import Definitions.hex_04.hex_2e.Def_Cryptography_AsymmetricExponent_Core
import Definitions.hex_77.hex_f9.Def_Cryptography_AsymmetricExponent_PolyTime

/-!
# `Q(a) = a^(N-1) mod N` is cheap: a verified logarithmic-cost algorithm

The FETQ quantity is interesting only because it costs nothing to compute.
This file makes that precise inside Lean: a binary (square-and-multiply)
modular exponentiation routine is defined, proved **correct**, and its
recursion depth is proved to be at most the binary length `Nat.size` of the
exponent.  Computing `Q(a)` therefore costs `O(log N)` modular multiplications
— no factorisation, no aggregation over many `a`.

Main results.

* `AsymmetricExponent.powMod_eq` — `powMod m a n = a^n % m` (strong induction on
  the exponent).
* `AsymmetricExponent.powModSteps_le_size` — the number of recursive halvings
  is at most `Nat.size n`.
* `AsymmetricExponent.fetq_eq_powMod` and
  `AsymmetricExponent.fetq_cost_logarithmic` — the FETQ quantity is computed by
  this routine at logarithmic cost.
-/

open AsymmetricExponent

theorem AsymmetricExponent.powModSteps_le_size: ∀ n : ℕ, powModSteps n ≤ Nat.size n := by sorry
