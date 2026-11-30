-- Prove2me | Theorems.hex_e6.hex_27.Thm_posTrace_smul
-- name    : posTrace_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:46:25.625127+00:00
-- url     : https://prove2.me/theorems/e62747de-0d59-516c-964e-570caeb78b84
-- title:
--   pos Trace smul: pos Trace smul
-- statement:
--   Positive homogeneity of the trace.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L286-L288
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L286-L288

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem posTrace_smul (c : ℝ) (hc : 0 ≤ c) (A : E →L[ℂ] E) :
    posTrace ((c : ℂ) • A) = ENNReal.ofReal c * posTrace A := by sorry
