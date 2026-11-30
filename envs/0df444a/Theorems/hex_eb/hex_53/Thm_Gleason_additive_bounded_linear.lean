-- Prove2me | Theorems.hex_eb.hex_53.Thm_Gleason_additive_bounded_linear
-- name    : Gleason.additive_bounded_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:25:57.530678+00:00
-- url     : https://prove2.me/theorems/eb536268-0ecf-46a7-997b-714ea5570807
-- title:
--   Gleason: additive bounded linear
-- statement:
--   **Cauchy's functional equation with a local bound.** An additive `g : ℝ → ℝ` that is bounded
--   on `[-1,1]` is linear: `g t = t · g 1`.
--
--   No continuity is assumed. The proof is the classical squeeze on `h y = g y − y · g 1`: `h` is
--   additive, kills every integer (`h m = m · h 1 = 0`), and is bounded on `[-1,1]`; for any `x` and
--   any `n ≥ 1`, `n · h x = h (n x − ⌊n x⌋)` lands in that bounded window, so
--   `|h x| ≤ (M + |g 1|)/n → 0`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L65-L147
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L65-L147

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}

theorem Gleason.additive_bounded_linear (g : ℝ → ℝ) (hadd : ∀ s t : ℝ, g (s + t) = g s + g t)
    {M : ℝ} (hM : ∀ t : ℝ, |t| ≤ 1 → |g t| ≤ M) (x : ℝ) : g x = x * g 1 := by sorry
