-- Prove2me | Theorems.hex_6f.hex_b2.Thm_RademacherWigner_edges_ne_first
-- name    : RademacherWigner.edges_ne_first
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T00:00:47.11615+00:00
-- url     : https://prove2.me/theorems/6fb2a6dd-f0b6-4ef0-a0d7-b2854d920f33
-- title:
--   In a nondegenerate closed 4-walk with `i ≠ k` and `j ≠ l`, the first edge
-- statement:
--   In a nondegenerate closed 4-walk with `i ≠ k` and `j ≠ l`, the first edge
--   `{i,j}` is traversed exactly once: the three other steps use different edges.
--
--   ```lean
--   theorem RademacherWigner.edges_ne_first{i j k l : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l)
--       (hli : l ≠ i) (hik : i ≠ k) (hjl : j ≠ l) :
--       edgeOf j k ≠ edgeOf i j ∧ edgeOf k l ≠ edgeOf i j ∧ edgeOf l i ≠ edgeOf i j := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Probability/WignerRademacherEnsemble.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Probability/WignerRademacherEnsemble.lean#L186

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

theorem RademacherWigner.edges_ne_first{i j k l : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l)
    (hli : l ≠ i) (hik : i ≠ k) (hjl : j ≠ l) :
    edgeOf j k ≠ edgeOf i j ∧ edgeOf k l ≠ edgeOf i j ∧ edgeOf l i ≠ edgeOf i j := by sorry
