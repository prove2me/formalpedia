-- Prove2me | Theorems.hex_e0.hex_8f.Thm_kyFan_ne_top
-- name    : kyFan_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:05:28.20058+00:00
-- url     : https://prove2.me/theorems/e08f2f5c-8360-58a9-82a1-13318cc8a48e
-- title:
--   ky Fan ne top: ky Fan ne top
-- statement:
--   The ky Fan ne top construction uses the ky Fan ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2889-L2890
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2889-L2890

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem kyFan_ne_top (m : ℕ) (A : E →L[ℂ] E) : kyFan m A ≠ ⊤ := by sorry
