-- Prove2me | Theorems.hex_ed.hex_cd.Thm_norm_starProjection_le
-- name    : norm_starProjection_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:54.405492+00:00
-- url     : https://prove2.me/theorems/edcd24de-03dd-5c47-920f-ca7f0d1b403d
-- title:
--   norm star Projection le: norm star Projection le
-- statement:
--   The norm star Projection le construction uses the norm star Projection le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3266-L3269
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3266-L3269

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem norm_starProjection_le (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    ‖K.starProjection‖ ≤ 1 := by sorry
