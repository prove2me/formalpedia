-- Prove2me | Theorems.hex_de.hex_e7.Thm_kyFan_le_mul_norm
-- name    : kyFan_le_mul_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:55:18.572095+00:00
-- url     : https://prove2.me/theorems/dee7eb51-e7e1-5276-8203-8f34affd2948
-- title:
--   ky Fan le mul norm: ky Fan le mul norm
-- statement:
--   `Φ_m(A) ≤ m ‖A‖ < ∞`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L947-L961
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L947-L961

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem kyFan_le_mul_norm (m : ℕ) (A : E →L[ℂ] E) : kyFan m A ≤ ENNReal.ofReal (m * ‖A‖) := by sorry
