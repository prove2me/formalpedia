-- Prove2me | Theorems.hex_76.hex_c1.Thm_QIT_LinearMap_adjointRangeIsometry_apply_adjoint
-- name    : QIT.LinearMap.adjointRangeIsometry_apply_adjoint
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:28:20.272039+00:00
-- url     : https://prove2.me/theorems/76c18255-bdf8-51ef-961b-8b4ca0d0c8bb
-- title:
--   The adjoint-range isometry applies to a canonical adjoint representative
-- statement:
--   The adjoint-range isometry applies to a canonical adjoint representative
--   by replacing `T₁.adjoint` with `T₂.adjoint`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/PartialIsometry.lean#L115-L138

import Definitions.hex_36.hex_ea.Def_QIT_States_Purification_PartialIsometry
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Partial isometry between adjoint ranges

This module isolates the second finite-dimensional linear-algebra step needed
by the purification-equivalence route registered from [Wilde2011Qst,
qit-notes.tex:10320-10338] and [Gour2024Resources,
BookQRT.tex:2051-2069].

Given equal target-side Gram operators `T.comp T.adjoint`, the adjoint ranges
are identified by the rule `T₁.adjoint y ↦ T₂.adjoint y`.  The equal-kernel
fact from `QIT.States.Purification.GramFacts` makes the rule well-defined, and the equal
adjoint-image inner-product fact makes it a `LinearIsometry`.
-/



open QIT



open QIT
open QIT.LinearMap

variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem QIT.LinearMap.adjointRangeIsometry_apply_adjoint
    {T₁ : E₁ →ₗ[ℂ] F} {T₂ : E₂ →ₗ[ℂ] F}
    (hGram : T₁.comp T₁.adjoint = T₂.comp T₂.adjoint) (y : F) :
    adjointRangeIsometry hGram ⟨T₁.adjoint y, LinearMap.mem_range_self T₁.adjoint y⟩ =
      ⟨T₂.adjoint y, LinearMap.mem_range_self T₂.adjoint y⟩ := by sorry
