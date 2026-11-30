-- Prove2me | Theorems.hex_f4.hex_94.Thm_abs_helmSymb_ge
-- name    : abs_helmSymb_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:24.728269+00:00
-- url     : https://prove2.me/theorems/f494560c-437c-5afc-b916-74c89a1a3c4f
-- title:
--   abs helm Symb ge: abs helm Symb ge
-- statement:
--   The abs helm Symb ge construction uses the abs helm Symb ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4018-L4028
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4018-L4028

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem abs_helmSymb_ge {k : ℝ} (hk : 0 < k) (ξ : ℂ) :
    2 * π * k * |‖ξ‖ - k / (2 * π)| ≤ |helmSymb k ξ| := by sorry
