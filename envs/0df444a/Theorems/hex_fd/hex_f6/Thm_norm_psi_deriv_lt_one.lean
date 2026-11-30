-- Prove2me | Theorems.hex_fd.hex_f6.Thm_norm_psi_deriv_lt_one
-- name    : norm_psi_deriv_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:41.192687+00:00
-- url     : https://prove2.me/theorems/fdf66bfa-abb9-5dfb-a764-7347b80183c2
-- title:
--   norm psi deriv lt one: norm psi deriv lt one
-- statement:
--   `|2c / (1 + |c|²)| < 1` for `|c| < 1`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2732-L2739
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2732-L2739

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set

theorem norm_psi_deriv_lt_one {c : ℂ} (hc : ‖c‖ < 1) :
    ‖2 * c / (1 + (starRingEnd ℂ) c * c)‖ < 1 := by sorry
