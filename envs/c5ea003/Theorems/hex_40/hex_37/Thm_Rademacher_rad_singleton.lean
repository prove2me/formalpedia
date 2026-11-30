-- Prove2me | Theorems.hex_40.hex_37.Thm_Rademacher_rad_singleton
-- name    : Rademacher.rad_singleton
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T14:41:15.431624+00:00
-- url     : https://prove2.me/theorems/40372fd1-14ab-4748-be82-4b88ce30bbda
-- title:
--   The Rademacher complexity of a single vector is zero.
-- statement:
--   The Rademacher complexity of a single vector is zero.
--
--   ```lean
--   theorem Rademacher.rad_singleton(v : Fin n → ℝ) : rad ({v} : Set (Fin n → ℝ)) = 0 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Logic/Rademacher/Basic.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Logic/Rademacher/Basic.lean#L67

-- Thm stub generated from Logic/Rademacher/Basic.lean
import Mathlib
import Definitions.hex_39.hex_52.Def_Logic_Rademacher_Basic
/-
# Empirical Rademacher complexity: definitions and basic calculus

This file sets up the *empirical Rademacher complexity* of a class of real vectors
indexed by a finite sample of size `n`.  If `F : Set (Fin n → ℝ)` is the restriction
of a hypothesis class to a sample `x₁, …, xₙ`, its empirical Rademacher complexity is

  `R(F) = 𝔼_σ [ sup_{v ∈ F} (1/n) ∑ i, σ i * v i ]`,

where `σ` ranges uniformly over the `2ⁿ` sign vectors in `{-1, 1}ⁿ`.
The expectation is realised as an explicit finite average over `Fin n → Bool`.

The basic calculus proved here: the complexity of a singleton vanishes, it is
monotone in the class, nonnegative for nonempty classes, homogeneous under scaling,
invariant under translation, and bounded by any uniform bound on the coordinates.
-/

open Rademacher

open Finset

variable {n : ℕ}

theorem Rademacher.rad_singleton(v : Fin n → ℝ) : rad ({v} : Set (Fin n → ℝ)) = 0 := by sorry
