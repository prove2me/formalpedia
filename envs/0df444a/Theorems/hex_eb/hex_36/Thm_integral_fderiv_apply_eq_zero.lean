-- Prove2me | Theorems.hex_eb.hex_36.Thm_integral_fderiv_apply_eq_zero
-- name    : integral_fderiv_apply_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:11.728345+00:00
-- url     : https://prove2.me/theorems/eb363be6-d1d9-47f2-8899-999322c268a7
-- title:
--   integral fderiv apply eq zero: integral fderiv apply eq zero
-- statement:
--   The integral of a directional derivative of a compactly supported `C¹` function vanishes.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7628-L7640
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7628-L7640

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem integral_fderiv_apply_eq_zero {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (v : ℂ) : ∫ x, fderiv ℝ g x v = 0 := by sorry
