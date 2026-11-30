-- Prove2me | Theorems.hex_d4.hex_f8.Thm_WignerSemicircle_sin_pow_mul_cos_sq_int
-- name    : WignerSemicircle.sin_pow_mul_cos_sq_int
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T00:01:59.518655+00:00
-- url     : https://prove2.me/theorems/d4f8c978-7d31-4f11-bc56-8cc929f45a13
-- title:
--   Sin pow mul cos sq int
-- statement:
--   Formal statement of `WignerSemicircle.sin_pow_mul_cos_sq_int` from the Aether Catalog (Probability). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem WignerSemicircle.sin_pow_mul_cos_sq_int(m : ℕ) :
--       (∫ t in (-(π / 2))..(π / 2), Real.sin t ^ m * Real.cos t ^ 2) =
--         sinPowInt m - sinPowInt (m + 2) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Probability/WignerSemicircleMoments.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Probability/WignerSemicircleMoments.lean#L100

-- Thm stub generated from Probability/WignerSemicircleMoments.lean
import Mathlib
import Definitions.hex_7e.hex_17.Def_Probability_WignerSemicircleMoments
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license.

# Moments of the Wigner semicircle law are the Catalan numbers

This file establishes the analytic half of the moment method for the Wigner
semicircle law: the `m`-th moment of the standard semicircle distribution
(density `√(4 - x²)/(2π)` on `[-2, 2]`) vanishes for odd `m` and equals the
Catalan number `Cₖ` for `m = 2k`.

The proof runs through the trigonometric substitution `x = 2 sin t`, the
Mathlib reduction formula `integral_sin_pow`, and the Catalan recursion
`(k+2) Cₖ₊₁ = 2(2k+1) Cₖ` extracted from the central binomial coefficients.
-/

open Real intervalIntegral MeasureTheory
open scoped Nat

open WignerSemicircle

noncomputable section



/-! ### Wallis integrals on `[-π/2, π/2]` -/






/-! ### The trigonometric substitution -/

theorem WignerSemicircle.sin_pow_mul_cos_sq_int(m : ℕ) :
    (∫ t in (-(π / 2))..(π / 2), Real.sin t ^ m * Real.cos t ^ 2) =
      sinPowInt m - sinPowInt (m + 2) := by sorry
