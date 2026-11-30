-- Prove2me | Theorems.hex_f6.hex_fd.Thm_isCompactOperator_subtypeL_comp
-- name    : isCompactOperator_subtypeL_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:11.610061+00:00
-- url     : https://prove2.me/theorems/f6fd9b9e-e3d5-5829-b40e-c3f9499e9373
-- title:
--   is Compact Operator subtype L comp: is Compact Operator subtype L comp
-- statement:
--   An operator factoring through a finite-dimensional subspace is compact.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3614-L3622
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3614-L3622

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem isCompactOperator_subtypeL_comp (K : Submodule ℂ E) [FiniteDimensional ℂ K]
    [K.HasOrthogonalProjection] (X : K →L[ℂ] K) :
    IsCompactOperator (K.subtypeL ∘L X ∘L K.orthogonalProjection) := by sorry
