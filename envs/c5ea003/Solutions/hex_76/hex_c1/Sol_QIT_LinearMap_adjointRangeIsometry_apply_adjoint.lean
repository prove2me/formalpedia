-- Prove2me | solution 1 for QIT.LinearMap.adjointRangeIsometry_apply_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:28:28.284908+00:00
-- url     : https://prove2.me/submissions/9af7337d-2f95-4a1c-97a7-1e63b96c311d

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

theorem solution
    {T₁ : E₁ →ₗ[ℂ] F} {T₂ : E₂ →ₗ[ℂ] F}
    (hGram : T₁.comp T₁.adjoint = T₂.comp T₂.adjoint) (y : F) :
    adjointRangeIsometry hGram ⟨T₁.adjoint y, LinearMap.mem_range_self T₁.adjoint y⟩ =
      ⟨T₂.adjoint y, LinearMap.mem_range_self T₂.adjoint y⟩ := by
  apply Subtype.ext
  let sy : F := Classical.choose (LinearMap.mem_range_self T₁.adjoint y)
  have hsy : T₁.adjoint sy = T₁.adjoint y :=
    Classical.choose_spec (LinearMap.mem_range_self T₁.adjoint y)
  have hker : sy - y ∈ LinearMap.ker T₁.adjoint := by
    rw [LinearMap.mem_ker]
    simp [hsy]
  have hker₂ : sy - y ∈ LinearMap.ker T₂.adjoint := by
    rwa [ker_adjoint_eq_of_comp_adjoint_eq hGram] at hker
  have hzero : T₂.adjoint (sy - y) = 0 := LinearMap.mem_ker.mp hker₂
  have hdiff : T₂.adjoint sy - T₂.adjoint y = 0 := by
    simpa using hzero
  change ↑(adjointRangeIsometry hGram ⟨T₁.adjoint y, LinearMap.mem_range_self T₁.adjoint y⟩) =
    T₂.adjoint y
  simp only [adjointRangeIsometry, LinearMap.coe_isometryOfInner, adjointRangeMap]
  change T₂.adjoint sy = T₂.adjoint y
  exact sub_eq_zero.mp hdiff
