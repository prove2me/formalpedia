-- Prove2me | Theorems.hex_ca.hex_8b.Thm_QIT_LinearIsometry_exists_extension_of_finrank_le
-- name    : QIT.LinearIsometry.exists_extension_of_finrank_le
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:28:18.551915+00:00
-- url     : https://prove2.me/theorems/ca8b6aac-9c25-5469-ad0a-c3c2387ae636
-- title:
--   Extend a subspace isometry into a larger finite-dimensional target space
-- statement:
--   Extend a subspace isometry into a larger finite-dimensional target space.
--
--   This is the reference-side extension step used after constructing the partial
--   isometry between adjoint ranges. It does not mention matrices or
--   purifications.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/ReferenceExtension.lean#L56-L108

import Definitions.hex_36.hex_ea.Def_QIT_States_Purification_PartialIsometry
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# Reference-side isometry extension

This module isolates the third finite-dimensional linear-algebra step needed
by the purification-equivalence route registered from [Wilde2011Qst,
qit-notes.tex:10320-10338] and [Gour2024Resources,
BookQRT.tex:2051-2069].

The statements stay at the abstract `LinearIsometry`/`Submodule` layer: matrix
coordinates, `ReferenceIsometry`, `PureVector`, fidelity, and Uhlmann's theorem
are handled by downstream leaves.
-/



open QIT



open QIT

open Module

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]

theorem QIT.LinearIsometry.exists_extension_of_finrank_le
    (S : Submodule ℂ E₁) (U : S →ₗᵢ[ℂ] E₂)
    (hfin : finrank ℂ E₁ ≤ finrank ℂ E₂) :
    ∃ V : E₁ →ₗᵢ[ℂ] E₂, ∀ x : S, V x = U x := by sorry
