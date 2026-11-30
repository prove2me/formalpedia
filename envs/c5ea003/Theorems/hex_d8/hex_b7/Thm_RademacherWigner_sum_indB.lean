-- Prove2me | Theorems.hex_d8.hex_b7.Thm_RademacherWigner_sum_indB
-- name    : RademacherWigner.sum_indB
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T00:03:33.742255+00:00
-- url     : https://prove2.me/theorems/d8b70392-453f-4ce6-ae16-903b5bed5df4
-- title:
--   Sum indB
-- statement:
--   Formal statement of `RademacherWigner.sum_indB` from the Aether Catalog (Probability). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem RademacherWigner.sum_indB(N : ℕ) :
--       (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, indB i j k l)
--         = (N:ℝ) * ((N:ℝ) - 1) ^ 2 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Probability/WignerRademacherEnsemble.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Probability/WignerRademacherEnsemble.lean#L341

-- Thm stub generated from Probability/WignerRademacherEnsemble.lean
import Mathlib
import Definitions.hex_45.hex_32.Def_Probability_WignerRademacherEnsemble
import Definitions.hex_7e.hex_17.Def_Probability_WignerSemicircleMoments
import Definitions.hex_91.hex_c7.Def_Probability_WignerTraceBridge
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license.

# The symmetric Rademacher Wigner ensemble and its spectral moments

This file constructs a concrete Wigner ensemble — the uniform measure on real
symmetric `N × N` sign matrices with zero diagonal — and computes the first
nontrivial normalised spectral moments of `W/√N` by the moment method:

* the second moment is **deterministically** `1 - 1/N` (self-averaging), and
* the expected fourth moment is exactly `(N-1)(2N-3)/N²`.

Both converge to the corresponding moments of the Wigner semicircle law,
`C₁ = 1` and `C₂ = 2` (see `Probability.WignerSemicircleMoments`), which is the
moment-method statement of the semicircle law at orders 2 and 4.

The key probabilistic input is a *sign-flip involution*: if some edge of the
closed walk `i → j → k → l → i` is traversed an odd number of times, flipping
the corresponding Rademacher variable negates the summand, so the expectation
vanishes.  This replaces the usual independence/factorisation argument by an
exact combinatorial symmetry.
-/

open Matrix BigOperators Finset

open RademacherWigner

variable {N : ℕ}















/-! ### The second spectral moment is deterministic -/


/-! ### Expectation over the ensemble -/






/-! ### The sign-flip involution -/



/-! ### The fourth moment -/

theorem RademacherWigner.sum_indB(N : ℕ) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, indB i j k l)
      = (N:ℝ) * ((N:ℝ) - 1) ^ 2 := by sorry
