-- Prove2me | Definitions.hex_45.hex_cc.Def_QIT_States_MaximallyMixed
-- name    : QIT_States_MaximallyMixed
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:01:13.270005+00:00
-- url     : https://prove2.me/theorems/45ccb812-dd25-51b0-a967-f7580be84bcb
-- title:
--   Canonical maximally mixed states
-- statement:
--   The normalized maximally mixed state and its state-level matrix, positivity,
--   marginal, and square-root identities live here so that protocol and entropy
--   modules can consume them without owning the construction.
--
--   The normalized maximally mixed state on a nonempty finite system.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/MaximallyMixed.lean

import Definitions.hex_c9.hex_3d.Def_QIT_States_Schatten
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Canonical maximally mixed states

The normalized maximally mixed state and its state-level matrix, positivity,
marginal, and square-root identities live here so that protocol and entropy
modules can consume them without owning the construction.
-/


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

namespace QIT

universe u v

noncomputable section

namespace State

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The normalized maximally mixed state on a nonempty finite system. -/
def maximallyMixed (a : Type u) [Fintype a] [DecidableEq a] [Nonempty a] : State a where
  matrix := (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix a)
  pos := by
    have hscalar : (0 : ℂ) ≤ (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card a : ℕ))
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one hscalar
  trace_eq_one := by
    rw [Matrix.trace_smul, Matrix.trace_one]
    have hcard : (Fintype.card a : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    norm_num [hcard]

@[simp]
theorem maximallyMixed_matrix [Nonempty a] :
    (maximallyMixed a).matrix =
      (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix a) :=
  rfl























end State

end
end QIT


